#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/return-site
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.InteriorSupplyFinal FrontierResearch.DomainDescentEdge
export LEAN_PATH="$tmp"
for name in ReturnPack ReturnDemand ReturnIdentity ReturnMap ReturnOnly; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
for name in FrozenChallenge FrozenCod FrozenSupply FrozenArrow FrozenSwitch FrozenMark FrozenProject FrozenEnv FrozenCarry FrozenChain FrozenLocal FrozenRepeat FrozenPack FrozenStart FrozenAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v FrozenStart
