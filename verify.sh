#!/usr/bin/env bash
# Run from a checkout with the pinned Lean and Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")"
python3 tools/check_sources.py
python3 tools/wiki_docs.py check
lake --rehash build
lake env lean Tests.lean
lake env lean docs/Examples.lean
lake env lean docs/CheckTheoremMap.lean
lake env lean Audit.lean
lake env lean CheckAll.lean
