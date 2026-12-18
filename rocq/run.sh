#!/bin/sh
# Check that Lean proofs from this repository carry over to Rocq statements.
#
# Stage 1 (host): for each exports/NAME.txt, export the listed Lean constants, and
#   everything they depend on, to _build/NAME.ndjson with Lean's bundled leanexport.
# Stage 2 (Docker): build rocq-lean-import, then compile theories/, which imports
#   those files and proves the Rocq statements from the imported Lean proofs.
set -eu

# Pinned versions.
ROCQ_IMAGE=rocq/rocq-prover@sha256:d96e6df5001b71bc4be0197d6ae37b5e264902c9954ca9784441312efdeb22bd # tag "dev": Rocq 9.4+alpha
LEAN_IMPORT_REV=8a4b777afdd5d31e8f6bddaccdac5c91c8d3b3df # rocq-community/rocq-lean-import master
CONTAINER=c4l-rocq-d96e6df5

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
mkdir -p "$here/_build" "$here/_deps"

# Stage 1: Lean export.
cd "$repo"
for list in "$here"/exports/*.txt; do
  name=$(basename "$list" .txt)
  modules=$(sed -n 's/^module //p' "$list")
  consts=$(sed -n 's/^const //p' "$list")
  # shellcheck disable=SC2086
  lake build $modules > "$here/_build/lake-build.log" 2>&1 ||
    { cat "$here/_build/lake-build.log"; exit 1; }
  # shellcheck disable=SC2086
  lake env leanexport $modules -- $consts > "$here/_build/$name.ndjson"
  echo "exported $name: $(wc -l < "$here/_build/$name.ndjson" | tr -d ' ') lines"
done

# Stage 2: Rocq.
if [ ! -d "$here/_deps/rocq-lean-import" ]; then
  mkdir "$here/_deps/rocq-lean-import"
  curl -sSfL "https://github.com/rocq-community/rocq-lean-import/archive/$LEAN_IMPORT_REV.tar.gz" |
    tar xz --strip-components=1 -C "$here/_deps/rocq-lean-import"
fi
if [ -z "${DOCKER_HOST:-}" ] && [ -S "$HOME/.colima/default/docker.sock" ]; then
  export DOCKER_HOST="unix://$HOME/.colima/default/docker.sock"
fi
if ! docker inspect "$CONTAINER" >/dev/null 2>&1; then
  docker run -d --name "$CONTAINER" -v "$here:/work" -w /work "$ROCQ_IMAGE" sleep infinity >/dev/null
fi
docker start "$CONTAINER" >/dev/null
docker exec "$CONTAINER" opam exec -- sh -c '
  set -e
  ocamlfind query yojson >/dev/null 2>&1 || opam install -y yojson
  cd /work/_deps/rocq-lean-import
  make -j4 >/dev/null
  make install >/dev/null 2>&1
  cd /work/theories
  rocq makefile -f _CoqProject -o Makefile
  make'
