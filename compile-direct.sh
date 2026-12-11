#!/usr/bin/env bash
# Optional independent module-by-module build. Supply the Mathlib 4.36.0 LEAN_PATH.
set -euo pipefail
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for f in SadicPisot/{Words,Incidence,Blocks,Language,Digits,Cofinal,Stream}.lean SadicPisot.lean; do
  echo "checking $f"
  lean -DwarningAsError=true -o "${f%.lean}.olean" "$f"
done
lean -DwarningAsError=true Audit.lean
