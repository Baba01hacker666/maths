#!/bin/bash
set -e
cd "$(dirname "$0")/.."

echo "=== lake build ==="
set +e
lake build 2>&1 | tee /tmp/lake_build.log
build_status=${PIPESTATUS[0]}
set -e
if [ "$build_status" -ne 0 ]; then
  echo "lake build failed with status $build_status"
  # Surface the Lean errors as GitHub annotations: the raw job log lives on a
  # host that some environments cannot reach, but annotations are served by
  # the regular API.
  grep -n "error:" /tmp/lake_build.log | head -60 | while IFS= read -r line; do
    echo "::error title=Lean build::${line}"
  done
  exit "$build_status"
fi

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
