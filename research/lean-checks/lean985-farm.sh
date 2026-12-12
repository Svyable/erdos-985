#!/bin/bash
# Farm-985 build harness (research/lean-checks/lean985.sh): elaborate 985 files
# with the direct lean binary against the prebuilt oleans of
# explicit-formula-core (same toolchain v4.35.0-rc2, same mathlib rev
# 0653561...). Local oleans go to /home/hatch/workspace/erdos-cook/erdos-985-farm-main/.farm-olean (recreated on demand;
# /tmp is wiped on VM restart). Kept in-repo so it survives restarts.
EFC=/home/hatch/workspace/erdos-cook/grh-conditional/explicit-formula-core
LEAN=/home/hatch/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean
P=$EFC/.lake/packages
export LEAN_PATH="$EFC/.lake/build/lib/lean:$P/mathlib/.lake/build/lib/lean:$P/batteries/.lake/build/lib/lean:$P/aesop/.lake/build/lib/lean:$P/Qq/.lake/build/lib/lean:$P/proofwidgets/.lake/build/lib/lean:$P/Cli/.lake/build/lib/lean:$P/plausible/.lake/build/lib/lean:$P/importGraph/.lake/build/lib/lean:$P/LeanSearchClient/.lake/build/lib/lean:/home/hatch/workspace/erdos-cook/erdos-985-farm-main/.farm-olean"
mkdir -p /home/hatch/workspace/erdos-cook/erdos-985-farm-main/.farm-olean
cd /home/hatch/workspace/erdos-cook/erdos-985-farm-main
exec "$LEAN" "$@"
