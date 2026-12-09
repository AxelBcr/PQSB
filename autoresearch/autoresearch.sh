#!/usr/bin/env bash
# Josh-answers autoresearch benchmark. Prints METRIC lines (primary: machine_checked, higher is better).
# Run from Git Bash:  bash autoresearch/autoresearch.sh   (any cwd)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WT="$(dirname "$HERE")"
SYNC="$(dirname "$WT")/ar_sync.sh"
LOGS="$(dirname "$WT")/logs"
STAMP="$HERE/.stamp"
export MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*'
T0=$SECONDS

# 1. JoshAudit.lean from claims.json (the loop edits claims.json only)
python "$HERE/ar_tool.py" gen

# 2. build only when a Lean file changed since the last successful build, else just sync
changed=1
if [ -f "$STAMP" ]; then
  n=$(find "$WT/Paper/introspection-lean" "$WT/pqsb-lean" \( -name .lake -o -name .script_bytes \) -prune -o \
      \( -name '*.lean' -o -name lakefile.toml -o -name lean-toolchain -o -name lake-manifest.json \) \
      ! -name JoshAudit.lean -newer "$STAMP" -print | wc -l)
  [ "$n" -eq 0 ] && changed=0
fi
build_ok=1
if [ "$changed" -eq 1 ]; then
  echo "== lake build (Lean changed since last good build)"
  touch "$HERE/.stamp.new"
  out=$(wsl.exe -d Ubuntu-24.04 -- bash /mnt/c/Users/axelb/Desktop/Project/PQSB/ar-wt/ar_sync.sh build | tr -d '\r')
  echo "$out"
  rc0=$(printf '%s\n' "$out" | grep -c '^rc=0$' || true)
  if [ "$rc0" -eq 2 ] && grep -q "Build completed successfully" "$LOGS/build.log" && grep -q "Build completed successfully" "$LOGS/build-pqsb.log"; then
    mv "$HERE/.stamp.new" "$STAMP"
  else
    build_ok=0; rm -f "$HERE/.stamp.new"
  fi
else
  echo "== no Lean change since last good build: sync only"
  wsl.exe -d Ubuntu-24.04 -- bash /mnt/c/Users/axelb/Desktop/Project/PQSB/ar-wt/ar_sync.sh sync | tr -d '\r'
fi
echo "T build/sync: $((SECONDS - T0))s"

# 3. axioms of every mapped Lean name
: > "$HERE/.josh_audit.out"
if [ "$build_ok" -eq 1 ]; then
  wsl.exe -d Ubuntu-24.04 -- bash -lc 'export PATH=$HOME/.elan/bin:$PATH; cd ~/pqsb-ar/Paper/introspection-lean && flock $HOME/.pqsb-lean.lock systemd-run --user --scope -q -p MemoryMax=6200M -p MemorySwapMax=0 lake env lean JoshAudit.lean' 2>&1 | tr -d '\r' > "$HERE/.josh_audit.out" || true
  echo "T lean audit: $((SECONDS - T0))s"
fi

# 4. script assertions
python "$HERE/josh_checks.py" 2>/dev/null | tr -d '\r' > "$HERE/.josh_checks.out" || true

# 5. per-claim status + METRIC lines
python "$HERE/ar_tool.py" status "$build_ok" "$HERE/.josh_audit.out" "$HERE/.josh_checks.out"
echo "T total: $((SECONDS - T0))s"
