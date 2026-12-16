#!/bin/bash
# usage: bash scripts/new_tool.sh <Name> [tool|problem]
set -e
cd "$(dirname "$0")/.."

name="$1"
kind="${2:-tool}"
if [ -z "$name" ]; then echo "usage: new_tool.sh <PascalCaseName> [tool|problem]"; exit 1; fi
if ! [[ "$name" =~ ^[A-Z][A-Za-z0-9]*$ ]]; then
  echo "Name must be PascalCase letters/digits (it is a Lean module name)"; exit 1
fi

if [ "$kind" = "problem" ]; then top="Problems"; else top="Tools"; fi
dir="$top/$name"
if [ -e "$dir" ]; then echo "$dir already exists"; exit 1; fi
mkdir -p "$dir"

cat > "$dir/README.md" <<EOF
# $name

**What it is:** (one sentence)
**State:** idea

## What the main theorem says
(one plain-English sentence, must match the Lean statement exactly)

## The math
(explanation, LaTeX is fine)

## Lean
- \`Defs.lean\`: definitions and statements
- \`Proofs.lean\`: proofs
- Main results: (list theorem names)

## How to use it
(short example)

## Conjectures / evidence
(unproved guesses and numerical checks go here, clearly labelled)

## Open bits
(what is unproved or unsure)
EOF

cat > "$dir/Defs.lean" <<EOF
import Mathlib

namespace $top.$name

-- definitions and theorem statements (as \`def ... : Prop\` or as theorems)

end $top.$name
EOF

cat > "$dir/Proofs.lean" <<EOF
import Mathlib
import $top.$name.Defs

namespace $top.$name

-- proofs

end $top.$name
EOF

cat > "$dir/NOTES.md" <<EOF
# Notes for $name (agent scratchpad)

## Next steps
- 

## Log
- $(date +%F): created

## Dead ends
- 
EOF

echo "| $dir | (agent) | idea | none | $(date +%F) | write statement |" >> STATUS.md
echo "Created $dir and added a row to STATUS.md"
