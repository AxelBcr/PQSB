"""Compare the pinned reference emitter's output with the independent script reader."""
import argparse
import ast
from hashlib import new, sha256
from pathlib import Path

from check_script import inspect

SOURCE_SHA256 = "65ce2d3bd9aaf4a4e4bd7679b83e49ebbe8e8e29d3dbf11b613707c2b1c9dd08"
OPCODES = {
    "IF": 0x63, "ELSE": 0x67, "ENDIF": 0x68, "ROLL": 0x7A, "MIN": 0xA3,
    "PICK": 0x79, "HASH160": 0xA9, "EQUALVERIFY": 0x88, "2DROP": 0x6D,
    "DROP": 0x75, "SIZE": 0x82, "LESSTHANOREQUAL": 0xA1, "VERIFY": 0x69,
    "OVER": 0x78, "CHECKSIGVERIFY": 0xAD, "CODESEPARATOR": 0xAB, "CHECKSIG": 0xAC,
}


def push(b):
    assert len(b) <= 75
    return bytes([len(b)]) + b


def num(n):
    if n < 17:
        return bytes([0x50 + n if n else 0])
    assert n < 128
    return push(bytes([n]))


def h160(b):
    return new("ripemd160", sha256(b).digest()).digest()


def emitter(source):
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("supply code/gate_lock.py from the reviewed archive")
    cls = next(t for t in ast.parse(raw).body if isinstance(t, ast.ClassDef) and t.name == "GateLock")
    build = next(t for t in cls.body if isinstance(t, ast.FunctionDef) and t.name == "__init__")
    # Execute the unchanged assembly block and methods, with fixtures for setup and missing imports.
    # Lines 101–123 begin after the secret generation and end before check_setup.
    assembly = [t for t in build.body if 101 <= t.lineno <= 123 and not isinstance(t, ast.Expr)]
    methods = [t for t in cls.body if isinstance(t, ast.FunctionDef) and t.name in {"pick_item","tree","pick"}]
    env = {"push":push, "push_num":num, "hash160":h160,
           "encode_der_sig": lambda r, s, h: f"fixture-{r}-{s}-{h}".encode()}
    env.update({"OP_"+name:code for name,code in OPCODES.items()})
    exec(compile(ast.Module(body=methods, type_ignores=[]), str(source), "exec"), env)
    fixture = type("Fixture", (), {t.name:env[t.name] for t in methods})
    return fixture, compile(ast.Module(body=assembly, type_ignores=[]), str(source), "exec"), env


def selector_path(index, banks):
    lo, hi = 0, banks
    path = ""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if index >= mid:
            path += "1"
            lo = mid
        else:
            path += "0"
            hi = mid
    return path


def check(source):
    fixture, block, env = emitter(source)
    key = bytes.fromhex("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
    count = 0
    for gates in (1,4):
        for banks in (1,2,3,4,5):
            for width in (1,16,28):
                f = fixture()
                f.fresh_pub, f.tight, f.n, f.banks, f.hashtype = key, True, width, banks, 1
                f.r = list(range(gates))
                f.caps = [65 + g % 4 for g in range(gates)]
                f.s0 = [[[b*width+i+1 for i in range(width)] for b in range(banks)] for _ in range(gates)]
                exec(block, env, dict(self=f, first=False, gates=gates, slots=False, tight=True, fit=False))
                result = inspect(f.script)
                assert result["key"] == key.hex() and len(result["gates"]) == gates
                for g, info in enumerate(result["gates"]):
                    assert (info["posX"],) == f.slot_at[g] and info["posMid"] == f.mid_at[g]
                    assert info["cap"] == f.caps[g]
                    expected = [[h160(env["encode_der_sig"](g, s, 1)).hex() for s in bank] for bank in f.s0[g]]
                    # The emitter visits the upper bank interval first, recursively.
                    assert info["banks"] == list(reversed(expected))
                    assert info["selector_paths"] == [selector_path(b, banks) for b in reversed(range(banks))]
                if (gates,banks,width) == (4,4,28):
                    print(f"four gates, four banks of 28: {len(f.script)} bytes; "
                          f"separator ends {[(x['posX'],x['posMid']) for x in result['gates']]}")
                    assert len(f.script) == 9663
                count += 1
    print(f"{count} layouts agree on commitments, caps, final key and every separator offset")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    check(parser.parse_args().source)
