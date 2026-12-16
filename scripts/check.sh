#!/bin/bash
set -e
cd "$(dirname "$0")/.."

echo "=== lake build ==="
lake build

echo
echo "=== sorry check ==="
if grep -rn --include=*.lean -w "sorry" Tools Shared Problems; then
  echo "(above: files containing sorry. OK only for tools marked 'in progress'/'stuck' or problems)"
else
  echo "no sorry found"
fi

echo
echo "=== forbidden things ==="
if grep -rn --include=*.lean -E "native_decide|^axiom |^ *axiom " Tools Shared Problems; then
  echo "FOUND forbidden usage above"
  exit 1
else
  echo "none"
fi

echo
echo "=== done ==="
