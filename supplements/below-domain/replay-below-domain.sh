#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/below-domain
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.LambdaInputCriterion FrontierResearch.SortPaths FrontierResearch.ProductHead FrontierResearch.ExtraArgument.Fixed.Normal FrontierResearch.DomainDescentClosed
export LEAN_PATH="$tmp"
lake env lean -R ../supplements/sort-recovery -o "$tmp/Recovery.olean" ../supplements/sort-recovery/Recovery.lean
for name in DomainPaths DomainReplay DomainSite DomainLocate DomainSpine; do
  lake env lean -R ../supplements/domain-lists -o "$tmp/$name.olean" "../supplements/domain-lists/$name.lean"
done
for name in BelowLocate BelowPrefix BelowNormal BelowSupply BelowCompare BelowGood BelowAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v BelowGood
