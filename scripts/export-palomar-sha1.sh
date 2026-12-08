#!/usr/bin/env bash
# Create a local SHA-1 snapshot without changing or publishing the source repository.
set -euo pipefail

if [ "$#" -ne 2 ]; then
  echo "Usage: $0 <source-commit> <new-output-directory>" >&2
  exit 2
fi
source_root=$(git rev-parse --show-toplevel)
revision=$(git -C "$source_root" rev-parse --verify --end-of-options "$1^{commit}")
output=$2
if [ -e "$output" ] || [ -L "$output" ]; then
  echo "Output must not already exist: $output" >&2
  exit 2
fi
mkdir -- "$output"
git -C "$source_root" archive --format=tar "$revision" | tar -xf - -C "$output"
git init -q --object-format=sha1 -b main "$output"
git -C "$output" -c core.autocrlf=false add --force -- .
timestamp=$(git -C "$source_root" show -s --format=%cI "$revision")
GIT_AUTHOR_DATE=$timestamp GIT_COMMITTER_DATE=$timestamp \
  git -C "$output" -c user.name='Erdos 514 snapshot export' -c user.email='snapshot@invalid.example' \
  -c commit.gpgsign=false -c core.hooksPath=/dev/null commit -qm \
  "Export Erdős 514 proof snapshot" -m "Source: https://github.com/Svyable/erdos-514/commit/$revision"
git -C "$output" rev-parse HEAD
