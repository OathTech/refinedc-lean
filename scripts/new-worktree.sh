#!/usr/bin/env bash
# Adapted from the sibling cerberus-lean-proj/scripts/new-worktree.sh pattern.
# Create a branch worktree with independent, offline-primed Lean state.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
usage() { echo "usage: scripts/new-worktree.sh <branch> [base-ref]"; }
if [[ ${1:-} == --help && $# -eq 1 ]]; then usage; exit 0; fi
[[ $# -ge 1 && $# -le 2 ]] || { usage >&2; exit 2; }
BRANCH="$1"
BASE="${2:-HEAD}"
git -C "$REPO" check-ref-format --branch "$BRANCH" >/dev/null
case "$BRANCH" in
  main|master) echo "new-worktree: choose a feature branch; landing requires owner approval" >&2; exit 2 ;;
esac

# Keep worktrees under the primary checkout even when invoked from a worktree.
IFS= read -r -d '' first < <(git -C "$REPO" worktree list --porcelain -z)
PRIMARY="${first#worktree }"
[[ "$PRIMARY" != "$first" && -d "$PRIMARY" ]] || {
  echo "new-worktree: could not locate the primary checkout" >&2; exit 1;
}
[[ ! -L "$PRIMARY/worktrees" ]] || {
  echo "new-worktree: worktrees/ must not be a shared symlink" >&2; exit 1;
}
DST="$PRIMARY/worktrees/${BRANCH//\//-}"
[[ ! -e "$DST" && ! -L "$DST" ]] || {
  echo "new-worktree: destination already exists: $DST" >&2; exit 1;
}

# Check local acquisition inputs before creating a branch. Never fetch here.
python3 "$REPO/scripts/setup-lean-deps.py" --check
mkdir -p "$PRIMARY/worktrees"
git -C "$REPO" worktree add -b "$BRANCH" "$DST" "$BASE"
trap 'echo "new-worktree: setup failed; worktree retained at $DST" >&2' ERR

# The C frontend is copied too when this checkout has one built at the pin the new branch uses. The copy is a full,
# independent workspace: the producer and the generated Lean are ready, with nothing shared. The OCaml switch is not
# copied (switches cannot be moved); it is needed only to rebuild the frontend, after a pin change.
FRONTEND=""
frontend_unprimed() { echo "C frontend not primed: $1. Provision it in the new worktree with docs/SETUP.md."; }
if ! cmp -s "$REPO/frontend/lakefile.lean" "$DST/frontend/lakefile.lean" \
    || ! cmp -s "$REPO/frontend/lake-manifest.json" "$DST/frontend/lake-manifest.json" \
    || ! cmp -s "$REPO/frontend/lean-toolchain" "$DST/frontend/lean-toolchain"; then
  frontend_unprimed "the new branch pins a different frontend"
elif [[ ! -f "$REPO/frontend/.lake/build/cerberus.rev" ]]; then
  frontend_unprimed "this checkout has no built frontend"
elif ! (cd "$REPO" && python3 -I scripts/setup-lean-deps.py --frontend --check) > /dev/null 2>&1; then
  frontend_unprimed "this checkout's frontend dependencies do not pass scripts/setup-lean-deps.py --frontend --check"
else
  FRONTEND=1
fi

python3 - "$REPO" "$DST" "$FRONTEND" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

source, destination, frontend = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
manifests = [destination / 'lake-manifest.json']
args = [sys.executable, str(destination / 'scripts/setup-lean-deps.py')]
if frontend:
    manifests.append(destination / 'frontend/lake-manifest.json')
    args.append('--frontend')
names = []
for manifest in manifests:
    for package in json.loads(manifest.read_text())['packages']:
        if package['type'] == 'git' and package['name'] not in names:
            names.append(package['name'])
            args.extend(['--source', f"{package['name']}={source / '.lake/packages' / package['name']}"])
subprocess.run(args, check=True)
PY

source "$REPO/scripts/env.sh"
cap python3 - "$REPO" "$DST" "$FRONTEND" <<'PY'
import json
from pathlib import Path
import shutil
import subprocess
import sys

source, destination, frontend = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
local_opam = source / 'deps/opam-bin/opam'
if local_opam.is_file():
    target = destination / 'deps/opam-bin/opam'
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(local_opam, target)

if (source / 'lean-toolchain').read_text() != (destination / 'lean-toolchain').read_text():
    print('Toolchain differs: leaving build caches empty.')
    sys.exit(0)

packages = [Path('.')]  # the one package: the library, its tests and the examples
if (destination / 'examples/project/lakefile.toml').is_file():
    packages.append(Path('examples/project'))
pinned = {}
manifests = ['lake-manifest.json']
if frontend:
    packages += [Path('frontend'), Path('frontend/tests/lean')]
    manifests.append('frontend/lake-manifest.json')
for manifest in manifests:
    for package in json.loads((destination / manifest).read_text())['packages']:
        if package['type'] == 'git':
            pinned[package['name']] = package
for package in pinned.values():
    checkout = source / '.lake/packages' / package['name']
    revision = subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
    if revision == package['rev']:
        packages.append(Path('.lake/packages') / package['name'] / (package.get('subDir') or ''))
    else:
        print(f"{package['name']}: pin differs; leaving its build cache empty.")

for package in packages:
    build = source / package / '.lake/build'
    if build.is_dir():
        target = destination / package / '.lake/build'
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(build, target, symlinks=False)
        print(f'Copied private build cache: {package}', flush=True)
PY
if [[ -n "$FRONTEND" ]]; then
  # what the frontend's build made inside the fetched Cerberus package (ignored there, so not in the clone above)
  for made in lean_frontend/generated lean_frontend/lem_sync.sha256 ocaml_frontend/generated ocaml_frontend/lem_sync.sha256 sibylfs/generated _build; do
    cp -a "$REPO/.lake/packages/CerberusLean/$made" "$DST/.lake/packages/CerberusLean/$made"
  done
  echo "C frontend primed from $REPO. Rebuilding it after a change of the Cerberus revision needs OCaml and Lem on PATH (docs/SETUP.md)."
fi
echo "Worktree ready: $DST (branch $BRANCH from $BASE)"
printf 'Build with: cd %q && lake build\n' "$DST"
