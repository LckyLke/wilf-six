#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Wilf.ThreeE
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for file in r46/Small.lean r39/Ranked.lean r45/Box.lean r46/Split.lean; do
    lean "research/$file"
done
