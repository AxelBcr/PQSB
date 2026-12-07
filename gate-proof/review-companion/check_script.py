"""Read an unpadded one-slot tight witnessScript. Run with a file of hex bytes."""
import argparse
import hashlib
import json
from pathlib import Path


def pushed_number(n):
    if n == 0:
        return b"\x00"
    if 1 <= n <= 16:
        return bytes([0x50 + n])
    raw = n.to_bytes((n.bit_length() + 7) // 8, "little")
    if raw[-1] & 0x80:
        raw += b"\x00"
    return bytes([len(raw)]) + raw


class Reader:
    def __init__(self, script):
        self.script = script
        self.i = 0

    def peek(self):
        return self.script[self.i:self.i + 1]

    def expect(self, literal):
        if not self.script.startswith(literal, self.i):
            raise ValueError(f"unexpected script bytes at offset {self.i}, expected {literal.hex()}")
        self.i += len(literal)

    def tree(self, path=""):
        if self.peek() == b"\x63":  # IF yes ELSE no ENDIF
            self.expect(b"\x63")
            yes = self.tree(path + "1")
            self.expect(b"\x67")
            no = self.tree(path + "0")
            self.expect(b"\x68")
            return yes + no
        entries = []
        while self.peek() == b"\x14":
            start = self.i + 1
            h = self.script[start:start + 20]
            if len(h) != 20:
                raise ValueError("truncated HASH160 commitment")
            self.expect(b"\x14" + h)
            entries.append(h.hex())
        if not entries:
            raise ValueError(f"empty bank at offset {self.i}")
        return [(path, entries)]


def inspect(script):
    r = Reader(script)
    gates = []
    while r.peek() == b"\xab":
        r.expect(b"\xab")
        pos_x = r.i
        leaves = r.tree()
        paths, banks = map(list, zip(*leaves))
        m = len(banks[0])
        if any(len(bank) != m for bank in banks):
            raise ValueError("branch widths differ")
        # Pick the hash, then compare it with HASH160 of the opening.
        r.expect(pushed_number(m) + b"\x7a" + pushed_number(m - 1) + b"\xa3\x7a")
        r.expect(pushed_number(m + 1) + b"\x79\xa9\x88")
        r.expect(b"\x6d" * ((m - 1) // 2) + b"\x75" * ((m - 1) % 2))
        r.expect(b"\x53\x79\x82")  # 3 PICK SIZE
        if r.i + 2 > len(script) or script[r.i] != 1:
            raise ValueError("expected a one-byte pushed cap")
        cap = script[r.i + 1]
        if not 65 <= cap <= 68:
            raise ValueError("cap outside reviewed range")
        r.expect(pushed_number(cap) + b"\xa1\x69\x75")
        r.expect(b"\x78\x53\x79\xad\x53\x79\x78\xad\xab")
        pos_mid = r.i
        r.expect(b"\xad\xad")
        gates.append(dict(cap=cap, posX=pos_x, posMid=pos_mid, banks=banks, selector_paths=paths))
    if not gates or len(script) - r.i != 35 or r.peek() != b"\x21":
        raise ValueError("expected one or more gates followed by a 33-byte key and CHECKSIG")
    key = script[r.i + 1:r.i + 34]
    if key[0] not in (2, 3):
        raise ValueError("expected compressed key prefix")
    r.expect(b"\x21" + key + b"\xac")
    return dict(script_sha256=hashlib.sha256(script).hexdigest(), gates=gates, key=key.hex())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(bytes.fromhex(args.file.read_text())), indent=2))
