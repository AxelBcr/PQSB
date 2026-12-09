#!/usr/bin/env bash
# Backpressure checks, run after autoresearch.sh: build ok, repo audit free of sorryAx, script_bytes 84 ok.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WT="$(dirname "$HERE")"
export MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*'

# 1. build_ok from the last autoresearch.sh run
python - "$HERE/status.json" <<'PY'
import json, sys
assert json.load(open(sys.argv[1]))["build_ok"] == 1, "build_ok is not 1 (run autoresearch.sh first)"
PY
echo "build_ok=1"

# 2. repo audit: no error, no sorryAx (the WSL tree was synced by autoresearch.sh)
wsl.exe -d Ubuntu-24.04 -- bash -lc 'export PATH=$HOME/.elan/bin:$PATH; cd ~/pqsb-ar/Paper/introspection-lean && flock $HOME/.pqsb-lean.lock systemd-run --user --scope -q -p MemoryMax=6200M -p MemorySwapMax=0 lake env lean Audit.lean' 2>&1 | tr -d '\r' > "$HERE/.audit_repo.out" || true
if grep -q "sorryAx" "$HERE/.audit_repo.out"; then echo "FAIL: sorryAx in Audit.lean output"; exit 1; fi
if grep -qE "error" "$HERE/.audit_repo.out"; then echo "FAIL: errors in Audit.lean output"; grep -m5 error "$HERE/.audit_repo.out"; exit 1; fi
n=$(grep -c "depends on axioms\|does not depend" "$HERE/.audit_repo.out" || true)
[ "$n" -gt 0 ] || { echo "FAIL: Audit.lean printed no axiom lines"; exit 1; }
echo "Audit.lean: $n axiom lines, no sorryAx"

# 3. script_bytes.py: 84 ok lines, no FAILED. It reads ~/pqsb-build; run a copy aimed at ~/pqsb-ar.
sed 's#~/pqsb-build/introspection-lean#~/pqsb-ar/Paper/introspection-lean#' \
  "$WT/Paper/introspection-lean/scripts/script_bytes.py" > "$WT/Paper/introspection-lean/scripts/_script_bytes_ar.py"
trap 'rm -f "$WT/Paper/introspection-lean/scripts/_script_bytes_ar.py"' EXIT
python "$WT/Paper/introspection-lean/scripts/_script_bytes_ar.py" 2>&1 | tr -d '\r' > "$HERE/.script_bytes.out" || true
ok=$(grep -c ' ok$' "$HERE/.script_bytes.out" || true)
if grep -q FAILED "$HERE/.script_bytes.out" || [ "$ok" -ne 84 ]; then
  echo "FAIL: script_bytes.py printed $ok ok lines (want 84)"; tail -5 "$HERE/.script_bytes.out"; exit 1
fi
echo "script_bytes.py: 84 ok"
echo "CHECKS PASSED"
