#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/domain-lists
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.LambdaInputCriterion FrontierResearch.SortPaths FrontierResearch.ProductHead FrontierResearch.PairedSort FrontierResearch.SortTransfer FrontierResearch.HeadFrame
export LEAN_PATH="$tmp"
lake env lean -R ../supplements/sort-recovery -o "$tmp/Recovery.olean" ../supplements/sort-recovery/Recovery.lean
lake env lean -R ../supplements -o "$tmp/CloudPilot23.olean" ../supplements/CloudPilot23.lean
lake env lean -R ../supplements/persistent-sorting -o "$tmp/CofinalSort.olean" ../supplements/persistent-sorting/CofinalSort.lean
for name in DomainPaths DomainReplay DomainSite DomainLocate DomainSpine DomainPeak DomainDouble DomainTable ListsAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v DomainTable
