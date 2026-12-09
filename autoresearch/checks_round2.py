"""Checks of worker round2: the tags builder against its Lean model (replayed), the KEY bound in bits, the BIP-39 word counts, the
notes PDFs at a commit. `check` is injected by josh_checks.py. Ids: round2.*"""
import ast
import hashlib
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
WT = HERE.parent
LEAN_DIR = WT / "Paper/introspection-lean"
BUILDER = LEAN_DIR / "scripts/builder_conformance.py"
BUILDER_LOG = LEAN_DIR / "scripts/builder_conformance.log"
QSB2 = WT / "pqai-btc-everything/implementation-app/qsb2"
REPLAY = HERE / "round2_builder_tags.json"
PQSB = pathlib.Path("C:/Users/axelb/Desktop/Project/PQSB")
NOTE = PQSB / "notes/favilla-key.tex"
ARGS = ["--builders", "tags", "--seeds", "10", "--rng", "20261208"]   # the run of builder_conformance.log


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _norm(b):
    return b.replace(b"\r\n", b"\n")


def _text(p):
    return pathlib.Path(p).read_bytes().decode("utf-8").replace("\r\n", "\n")


def _builder_inputs():
    """sha256 of everything the run depends on: the script, the Lean files of its model (its MODEL list) and DER.lean, the qsb2
    modules it runs, and its arguments."""
    model = next(ast.literal_eval(n.value) for n in ast.parse(_text(BUILDER)).body
                 if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "MODEL")
    files = {"script": BUILDER, **{m: LEAN_DIR / m for m in model}, "DER.lean": WT / "pqsb-lean/PQSB/DER.lean",
             **{"qsb2/" + p.name: p for p in sorted(QSB2.glob("*.py"))}}
    ins = {k: _sha(_norm(p.read_bytes())) for k, p in files.items()}
    ins["args"] = " ".join(ARGS)
    return ins


def _run_builder():
    """Run the tags levels of builder_conformance.py under the global Lean lock (WSL has 7 GB: one Lean job at a time); about a minute."""
    lock = subprocess.Popen(["wsl.exe", "-d", "Ubuntu-24.04", "--", "bash", "-c", "exec 9>$HOME/.pqsb-lean.lock; flock 9; echo LOCKED; read x"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert lock.stdout.readline().strip() == "LOCKED"
    try:
        with tempfile.TemporaryDirectory() as tmp:
            r = subprocess.run([sys.executable, str(BUILDER), *ARGS, "--log", str(pathlib.Path(tmp) / "b.log")],
                               capture_output=True, text=True, encoding="utf-8")
    finally:
        lock.stdin.close()
        lock.wait()
    return r.stdout + "exit %d\n" % r.returncode


def _builder_output():
    want = _builder_inputs()
    if REPLAY.exists() and not os.environ.get("AR_ROUND2_RERUN"):
        rec = json.loads(REPLAY.read_text(encoding="utf-8"))
        if rec["inputs"] == want:
            return rec["output"]
    out = _run_builder()
    REPLAY.write_text(json.dumps({"inputs": want, "output": out}, indent=1) + "\n", encoding="utf-8")
    return out


_LEVELS = re.compile(r"^tags level 64\n.*?caught by numbers\n", re.S | re.M)
_EDGE = re.compile(r"^segwit: the test of the free part.*?\n\n", re.S | re.M)


@check("round2.builder_tags_conformance")
def _builder_tags():
    out = _builder_output()
    assert re.search(r"every comparison agrees; \d+ s\nexit 0\n$", out), "the run did not agree"
    assert "DIFFER" not in out and "NOT CAUGHT" not in out and "harness error" not in out and "warning: the WSL build tree differs" not in out
    assert len(re.findall(r"^tags level (\d+)$", out, re.M)) == 10
    assert re.search(r"^  tags +10 levels, 200 cases, +260 keys, +26962 secrets, +181264 comparisons$", out, re.M)
    assert "(7 of 7 caught" in out
    assert "axioms they depend on: Classical.choice, Quot.sound, propext" in out
    log = _text(BUILDER_LOG)
    for rx in (_LEVELS, _EDGE):
        a, b = rx.search(out), rx.search(log)
        assert a and b and a.group(0) == b.group(0), "the replay differs from builder_conformance.log: " + rx.pattern[:30]
    assert out.count("  refusal          same (") == 10 and out.count("  commitment       same (") == 10 and out.count("  numbers          same (") == 10
    sys.path.insert(0, str(WT / "pqai-btc-everything/implementation-app"))
    from qsb2 import p2wsh_tags, predicate
    assert predicate.bounds(59)[1] == 2 ** 247 - 1
    assert all(max(v[0]) == 59 for v in p2wsh_tags.LEVELS.values()) and len(p2wsh_tags.LEVELS) == 10


def _lean_exponents(path, name):
    """The three exponents (a, b, c) of `(Q (kappa + 2^-a) + (Q + 1) 2^-b)(1 + 2^-c)` as the theorem `name` states it."""
    src = _text(path)
    stmt = src[src.index("theorem " + name + " "):]
    stmt = stmt[:stmt.index(":= by")]
    m = re.search(r"\(Q : ℝ≥0∞\) \* \(κ \+ \(2 \^ (\d+)\)⁻¹\) \+ \(\(Q \+ 1 : ℕ\) : ℝ≥0∞\) \* \(2 \^ (\d+)\)⁻¹\) \*\s+\(1 \+ \(2 \^ (\d+)\)⁻¹\)", stmt)
    assert m, "statement of %s not in the expected form" % name
    return tuple(map(int, m.groups()))


def _bits(Q, k, a, b, c):
    """-log2(bound / Q) for kappa = 2^-k."""
    bound = (Fraction(1, 2 ** k) + Fraction(1, 2 ** a) + Fraction(Q + 1, Q * 2 ** b)) * (1 + Fraction(1, 2 ** c))
    return -math.log2(float(bound))


def _table():
    """The rows of Table bits of the note: kappa exponent and the bits at Q = 1, 11, >= 2^20."""
    rows = re.findall(r"(\d+) uniform words & \$2\^\{-(\d+)\}\$ & ([\d.]+) & ([\d.]+) & ([\d.]+) \\\\", _text(NOTE))
    return {int(w): (int(k), *map(float, v)) for w, k, *v in rows}


@check("round2.key_bits_per_query")
def _key_bits():
    tab = _table()
    assert set(tab) == {12, 24} and tab[12][0] == 128 and tab[24][0] == 256, tab
    e79 = _lean_exponents(LEAN_DIR / "Introspection/PQSB/FavillaKey64.lean", "favilla_key64_code_at_rest")
    e113 = _lean_exponents(LEAN_DIR / "Introspection/Josh/Key113x64.lean", "favilla_key64_code_at_rest_113")
    assert e79 == (511, 152, 81) and e113 == (511, 152, 125), (e79, e113)
    for words, (k, *printed) in tab.items():
        for e in (e79, e113):
            got = [_bits(Q, k, *e) for Q in (1, 11, 2 ** 20)]
            assert all(abs(g - p) < 0.005 for g, p in zip(got, printed)), (words, e, got, printed)
            assert abs(_bits(2 ** 40, k, *e) - printed[2]) < 0.005
    for e in (e79, e113):
        assert [round(_bits(Q, 256, *e), 2) for Q in (1, 11, 2 ** 20, 2 ** 40)] == [151.00, 151.87, 152.00, 152.00]
        assert [round(_bits(Q, 128, *e), 2) for Q in (1, 11, 2 ** 20, 2 ** 40)] == [128.00] * 4


@check("round2.bip39_words_grover")
def _bip39():
    c = (PQSB / "favilla-key-main/g0/src/bip39_words.c").read_text(encoding="utf-8")
    m = re.search(r"int elen = \(wc == (\d+)\) \? (\d+) : \(wc == (\d+)\) \? (\d+) : 0;", c)
    assert m and "bits[elen] = h[0];" in c, "the KEY's word count rule is not in the expected form"
    wc1, e1, wc2, e2 = map(int, m.groups())
    for wc, elen in ((wc1, e1), (wc2, e2)):
        ent = 8 * elen
        cs = ent // 32                      # BIP-39: ENT/32 checksum bits, from the first byte of SHA-256(entropy)
        assert cs <= 8 and ent + cs == 11 * wc, (wc, ent, cs)
    assert [(8 * e1, 8 * e1 // 32), (8 * e2, 8 * e2 // 32)] == [(128, 4), (256, 8)] and (wc1, wc2) == (12, 24)
    assert (11 * wc1, 11 * wc2) == (132, 264)
    # Grover on n uniform bits takes (pi/4) 2^(n/2) evaluations: 2^(n/2) up to the factor pi/4
    for ent, half in ((128, 64), (256, 128)):
        assert abs(math.log2(math.pi / 4 * 2 ** (ent // 2)) - half) < 0.5 and ent // 2 == half


NOTES_COMMIT = "e79a3830bc8cd83b8b55c3ff8b83abb3b003a009"


@check("round2.notes_pdfs_at_commit")
def _pdfs():
    def git(*a, raw=False):
        r = subprocess.run(["git", *a], cwd=WT, capture_output=True)
        assert r.returncode == 0, "git %s: %s" % (" ".join(a), r.stderr.decode()[:200])
        return r.stdout
    assert git("cat-file", "-t", NOTES_COMMIT).strip() == b"commit"
    for pdf in ("favilla-key.pdf", "results.pdf"):
        git("cat-file", "-e", "%s:notes/%s" % (NOTES_COMMIT, pdf))
        blob = git("cat-file", "blob", "%s:notes/%s" % (NOTES_COMMIT, pdf))
        assert blob.startswith(b"%PDF-") and b"%%EOF" in blob[-2048:], pdf
