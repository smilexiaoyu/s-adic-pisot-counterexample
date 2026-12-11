#!/usr/bin/env bash
# Run inside "lake env" after lake build, or with LEAN_PATH set to matching dependencies.
# Accept no flags by default. For a locally generated, trusted export on platforms
# without bwrap the caller can supply --inadvisably-no-sandbox explicitly.
set -euo pipefail
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lean -DwarningAsError=true Audit.lean
leanexport SadicPisot -- SadicPisot.tiling_counterexample > tiling.ndjson
wc -lc tiling.ndjson
shasum -a 256 tiling.ndjson
lake check --from-export=tiling.ndjson --paranoid --json "$@"
