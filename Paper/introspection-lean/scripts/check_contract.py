"""Check that Audit.lean, README.md and the paper cite the same Lean theorems.

Run: python Paper/introspection-lean/scripts/check_contract.py
Exit code 1 on any error; warnings do not fail the run.

Errors
  E1  a name in Audit.lean that no declaration has
  E2  an Audit theorem that README.md does not mention
  E3  a theorem cited in README.md or in the paper that Audit.lean does not print
  E4  a .lean path in README.md or in a docstring that does not exist
  E5  in files added since the authors' commit BASE: sorry, admit, native_decide,
      maxHeartbeats, lines over 100 characters, em-dash
Names listed in scripts/contract_allow.txt are exempt from E2 and E3 (the authors'
theorems that the README cites by file, intermediate lemmas it explains on purpose).
Warning
  W1  declarations in different files with the same body (a copied helper)
"""
import collections
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "Introspection"
TEX = ROOT.parent / "introspection-pqsb.tex"
ALLOW = ROOT / "scripts" / "contract_allow.txt"
PQSB_LEAN = ROOT.parent.parent / "pqsb-lean"  # the authors' other project, cited as pqsb-lean/...
BASE = "3580b12"  # the authors' main as last merged; their files keep their own style

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?P<priv>private\s+)?(?:(?:protected|noncomputable)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+"
    r"(?P<name>[^\s:({\[]+)", re.M)


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def index():
    """Full name -> (kind, file, body) for every declaration of Introspection/."""
    decls = {}
    for path in sorted(SRC.rglob("*.lean")):
        lines = strip_comments(path.read_text(encoding="utf-8")).split("\n")
        stack, starts = [], []
        for n, line in enumerate(lines):
            m = re.match(r"\s*namespace\s+(\S+)", line)
            if m:
                stack.append(m.group(1))
            m = re.match(r"\s*end\s+(\S+)\s*$", line)
            if m and stack and stack[-1] == m.group(1):
                stack.pop()
            m = DECL.match(line)
            if m:
                starts.append((n, ".".join(stack), m))
        for k, (n, ns, m) in enumerate(starts):
            end = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
            full = f"{ns}.{m['name']}" if ns else m["name"]
            body = "\n".join(lines[n:end]).split("\n\n")[0]  # a declaration ends at a blank line
            decls[full] = (m["kind"], path.relative_to(ROOT).as_posix(), body)
    return decls


def added_files():
    """Lean files that the authors' commit does not have (all of them without git)."""
    try:
        out = subprocess.run(["git", "ls-tree", "-r", "--name-only", BASE, "."], cwd=ROOT,
                             capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return set(SRC.rglob("*.lean"))
    old = set(out.split())  # paths relative to ROOT
    return {p for p in SRC.rglob("*.lean") if p.relative_to(ROOT).as_posix() not in old}


def main():
    decls = index()
    theorems = {n for n, d in decls.items() if d[0] in ("theorem", "lemma")}
    errors, warnings = [], []
    audit_text = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    audit = set(re.findall(r"^#(?:print axioms|check @?)\s*(\S+)", audit_text, re.M))
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    tex = TEX.read_text(encoding="utf-8") if TEX.exists() else ""
    allow = set(ALLOW.read_text().split()) if ALLOW.exists() else set()

    def exempt(name):
        return any(name == a or name.endswith("." + a) for a in allow)

    for name in sorted(audit - decls.keys()):
        errors.append(f"E1 {name}: in Audit.lean, no such declaration")
    ticks = set(re.findall(r"`([A-Za-z_][\w.']*)`", readme))
    for name in sorted(audit & theorems):
        if not exempt(name) and not any(name == t or name.endswith("." + t) for t in ticks):
            errors.append(f"E2 {name}: printed by Audit.lean, not in README.md")
    cited = {(t, "README.md") for t in ticks}
    cited |= {(t, "the paper") for t in re.findall(r"\\lean\{([^}]*)\}", tex)}
    for token, where in sorted(cited):
        hits = {n for n in theorems if n == token or n.endswith("." + token)}
        if hits and not hits & audit and not exempt(token):
            errors.append(f"E3 {token}: cited in {where}, not in Audit.lean")

    sources = sorted(SRC.rglob("*.lean"))
    rels = {p.relative_to(ROOT).as_posix() for p in sources} | {"Audit.lean"}
    rels |= {"pqsb-lean/" + p.relative_to(PQSB_LEAN).as_posix()
             for p in PQSB_LEAN.rglob("*.lean") if ".lake" not in p.parts}
    docs = [("README.md", readme)]
    docs += [(p.relative_to(ROOT).as_posix(), p.read_text(encoding="utf-8")) for p in sources]
    for where, text in docs:
        for path in set(re.findall(r"[\w/-]+\.lean", text)):
            if not any(r == path or r.endswith("/" + path) for r in rels):
                errors.append(f"E4 {where}: names {path}, which does not exist")

    banned = re.compile(r"\b(sorry|admit|native_decide|maxHeartbeats)\b")
    for p in sorted(added_files()):
        rel, text = p.relative_to(ROOT).as_posix(), p.read_text(encoding="utf-8")
        for n, line in enumerate(text.split("\n"), 1):
            if len(line) > 100:
                errors.append(f"E5 {rel}:{n}: {len(line)} characters")
            if "\u2014" in line:
                errors.append(f"E5 {rel}:{n}: em-dash")
        for n, line in enumerate(strip_comments(text).split("\n"), 1):
            m = banned.search(line)
            if m:
                errors.append(f"E5 {rel}:{n}: {m.group(1)}")

    bodies = collections.defaultdict(list)
    for name, (_, path, body) in decls.items():
        short = name.rsplit(".", 1)[-1]
        norm = re.sub(r"'(?!\w)|^private ", "", body.replace(short, "_"))
        if body.count("\n") >= 3:
            bodies[re.sub(r"\s+", " ", norm).strip()].append(f"{path}:{short}")
    for places in bodies.values():
        if len({p.split(":")[0] for p in places}) > 1:
            warnings.append("W1 same body: " + ", ".join(sorted(places)))

    for line in errors + warnings:
        print(line)
    print(f"{len(errors)} errors, {len(warnings)} warnings")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
