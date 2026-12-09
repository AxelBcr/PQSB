"""Script assertions of the Josh-answers autoresearch loop.

Register an assertion with @check("<id>"); a claim in claims.json points at it with
{"type": "script", "id": "<id>"}. A check passes when its function returns without raising
(use assert, with a message). Prints "PASS <id>" or "FAIL <id>: <why>" per check and always
exits 0: autoresearch.sh decides from the lines, so one broken check cannot hide the others.

    python autoresearch/josh_checks.py
"""
import sys
import traceback

CHECKS = {}


def check(check_id):
    def register(fn):
        assert check_id not in CHECKS, "duplicate check id " + check_id
        CHECKS[check_id] = fn
        return fn
    return register


@check("selftest")
def _selftest():
    assert 80 / 2 == 40, "the framework itself runs"


# ---- assertions go below (the loop adds them), or in autoresearch/checks_<name>.py ----
# A checks_<name>.py module uses `check` without importing it: it is injected before the module runs,
# so parallel workers each own one module and never edit this file.
def _load_modules():
    import importlib.util
    import pathlib
    for path in sorted(pathlib.Path(__file__).resolve().parent.glob("checks_*.py")):
        spec = importlib.util.spec_from_file_location(path.stem, path)
        mod = importlib.util.module_from_spec(spec)
        mod.check = check
        spec.loader.exec_module(mod)


_load_modules()


def main():
    for check_id, fn in CHECKS.items():
        try:
            fn()
            print("PASS " + check_id)
        except Exception as e:  # noqa: BLE001 - any failure is a FAIL line, never a crash
            why = (str(e) or type(e).__name__).splitlines()[0]
            print("FAIL %s: %s" % (check_id, why))
            traceback.print_exc(file=sys.stderr)


if __name__ == "__main__":
    main()
