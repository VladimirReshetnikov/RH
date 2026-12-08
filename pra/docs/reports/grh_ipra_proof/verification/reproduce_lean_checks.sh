#!/usr/bin/env bash
# Source-inspected recipe; no Lean/Lake execution was performed for this report.
# Default: verify the checkout and print the plan. --execute runs the commands.
set -euo pipefail

readonly GRH_AUDIT_PIN=22f696fb31ca5f396fe728952001dacb638a5bd5
readonly GRH_ROOT_TOOLCHAIN=leanprover/lean4:v4.32.0
readonly GRH_SOURCE_TOOLCHAIN=leanprover/lean4:v4.35.0

usage() {
  cat <<'USAGE'
Usage: reproduce_lean_checks.sh CHECKOUT [--execute] [--full-ipra-audit]
       [--source-bridges] [--logs DIRECTORY]

CHECKOUT must already be at the exact reviewed commit, with both pinned
toolchains and both projects' local dependencies provisioned independently.
No toolchain install, lake update, cache download, reset, or clean is run.
The default prints a plan. --execute permits normal local build outputs.
--full-ipra-audit builds the broad IPRADerivations.Checks.Axioms audit.
--source-bridges also builds six source helper modules outside Main's closure.
USAGE
}

[[ $# -ge 1 ]] || { usage >&2; exit 2; }
if [[ $1 == --help || $1 == -h ]]; then usage; exit 0; fi
GRH_AUDIT_CHECKOUT=$(cd -- "$1" && pwd -P)
shift
GRH_AUDIT_EXECUTE=0
GRH_AUDIT_FULL=0
GRH_AUDIT_BRIDGES=0
GRH_AUDIT_LOGS=
while [[ $# -gt 0 ]]; do
  case "$1" in
    --execute) GRH_AUDIT_EXECUTE=1 ;;
    --full-ipra-audit) GRH_AUDIT_FULL=1 ;;
    --source-bridges) GRH_AUDIT_BRIDGES=1 ;;
    --logs)
      [[ $# -ge 2 ]] || { usage >&2; exit 2; }
      GRH_AUDIT_LOGS=$2
      shift
      ;;
    --help|-h) usage; exit 0 ;;
    *) printf 'Unknown argument: %s\n' "$1" >&2; exit 2 ;;
  esac
  shift
done

GRH_AUDIT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
GRH_AUDIT_CHECK_FILE=$GRH_AUDIT_DIR/CheckExistingEndpoints.lean
GRH_AUDIT_SOURCE=$GRH_AUDIT_CHECKOUT/grh/Lean/grh

GRH_AUDIT_HEAD=$(git -C "$GRH_AUDIT_CHECKOUT" rev-parse HEAD)
[[ $GRH_AUDIT_HEAD == "$GRH_AUDIT_PIN" ]] || {
  printf 'Wrong revision: expected %s; found %s\n' "$GRH_AUDIT_PIN" "$GRH_AUDIT_HEAD" >&2
  exit 1
}
git -C "$GRH_AUDIT_CHECKOUT" diff --quiet "$GRH_AUDIT_PIN" -- \
  lakefile.toml lake-manifest.json lean-toolchain \
  pra/ConciseIPRA/Lean pra/Derivations/Lean grh/Lean/grh || {
  printf 'Tracked inputs differ from the reviewed commit; use a separate clean checkout.\n' >&2
  exit 1
}
[[ $(<"$GRH_AUDIT_CHECKOUT/lean-toolchain") == "$GRH_ROOT_TOOLCHAIN" ]]
[[ $(<"$GRH_AUDIT_SOURCE/lean-toolchain") == "$GRH_SOURCE_TOOLCHAIN" ]]
[[ -f $GRH_AUDIT_CHECK_FILE && -f $GRH_AUDIT_SOURCE/scripts/PrintAxioms.lean ]]

# Every import is an actual module in the root Lake project. Prefix '+' selects
# a module target rather than relying on an identically named library target.
mapfile -t GRH_AUDIT_ROOT_TARGETS < <(awk '$1 == "import" {print "+" $2}' "$GRH_AUDIT_CHECK_FILE")
GRH_AUDIT_SOURCE_TARGETS=(+Main)
if [[ $GRH_AUDIT_BRIDGES == 1 ]]; then
  # These later finite source interfaces are not all in Main's import closure.
  GRH_AUDIT_SOURCE_TARGETS+=(
    +New.Reduction.EffectiveProjectedIndex
    +New.Reduction.ProjectedIndexArithmetic
    +New.Reduction.ProjectedIndexCertificate
    +New.Reduction.FiniteTargetIndex
    +New.Reduction.ThetaCoordinateExpansion
    +New.Reduction.ThetaKernelExpansion
  )
fi

show_command() {
  local project=$1
  shift
  printf 'In %s:\n  ' "$project"
  printf '%q ' "$@"
  printf '\n'
}

show_command "$GRH_AUDIT_CHECKOUT" elan run "$GRH_ROOT_TOOLCHAIN" lake \
  --no-cache --keep-toolchain --rehash build "${GRH_AUDIT_ROOT_TARGETS[@]}"
show_command "$GRH_AUDIT_CHECKOUT" elan run "$GRH_ROOT_TOOLCHAIN" lake \
  --no-cache --keep-toolchain env lean -Dpp.explicit=true -Dpp.universes=true \
  -Dpp.fullNames=true "$GRH_AUDIT_CHECK_FILE"
if [[ $GRH_AUDIT_FULL == 1 ]]; then
  show_command "$GRH_AUDIT_CHECKOUT" elan run "$GRH_ROOT_TOOLCHAIN" lake \
    --no-cache --keep-toolchain --rehash build +IPRADerivations.Checks.Axioms
fi
show_command "$GRH_AUDIT_SOURCE" elan run "$GRH_SOURCE_TOOLCHAIN" lake \
  --no-cache --keep-toolchain --rehash build "${GRH_AUDIT_SOURCE_TARGETS[@]}"
show_command "$GRH_AUDIT_SOURCE" elan run "$GRH_SOURCE_TOOLCHAIN" lake \
  --no-cache --keep-toolchain env lean scripts/PrintAxioms.lean

[[ $GRH_AUDIT_EXECUTE == 1 ]] || {
  printf '\nPlan only. No Lean or Lake commands were executed.\n'
  exit 0
}

command -v elan >/dev/null || { printf 'elan is required; no installation attempted.\n' >&2; exit 1; }
command -v python3 >/dev/null || { printf 'python3 is required for local dependency checks.\n' >&2; exit 1; }

# Fail before Lake if any locked dependency is absent, at another revision, or
# modified. This is a local check only; it neither provisions nor migrates caches.
python3 - "$GRH_AUDIT_CHECKOUT" "$GRH_AUDIT_SOURCE" <<'PY'
import json
import pathlib
import subprocess
import sys

for project_arg in sys.argv[1:]:
    project = pathlib.Path(project_arg)
    manifest = json.loads((project / "lake-manifest.json").read_text())
    packages = project / manifest.get("packagesDir", ".lake/packages")
    for entry in manifest["packages"]:
        if entry["type"] != "git":
            raise SystemExit(f"Review unsupported dependency kind before running: {entry['name']}")
        dependency = packages / entry["name"]
        if not dependency.is_dir():
            raise SystemExit(f"Missing local dependency: {dependency}; provision it separately")
        head = subprocess.check_output(
            ["git", "-C", str(dependency), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != entry["rev"]:
            raise SystemExit(f"Wrong local dependency revision: {dependency}: {head}")
        subprocess.run(
            ["git", "-C", str(dependency), "diff", "--quiet", "HEAD", "--"], check=True
        )
        print(f"Local dependency verified: {entry['name']} {head}")
PY

# Do not inherit an unrelated Lean search path. 'elan run' without '--install'
# fails for an unavailable pinned toolchain instead of installing it.
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
if [[ -z $GRH_AUDIT_LOGS ]]; then
  GRH_AUDIT_LOGS=$(mktemp -d "${TMPDIR:-/tmp}/grh-ipra-checks.XXXXXX")
else
  mkdir -p -- "$GRH_AUDIT_LOGS"
  GRH_AUDIT_LOGS=$(cd -- "$GRH_AUDIT_LOGS" && pwd -P)
fi

run_logged() {
  local project=$1
  local logfile=$2
  shift 2
  (cd -- "$project" && "$@") 2>&1 | tee "$GRH_AUDIT_LOGS/$logfile"
}

run_logged "$GRH_AUDIT_CHECKOUT" root-toolchain.log elan run "$GRH_ROOT_TOOLCHAIN" lean --version
run_logged "$GRH_AUDIT_SOURCE" source-toolchain.log elan run "$GRH_SOURCE_TOOLCHAIN" lean --version
run_logged "$GRH_AUDIT_CHECKOUT" root-build.log elan run "$GRH_ROOT_TOOLCHAIN" lake \
  --no-cache --keep-toolchain --rehash build "${GRH_AUDIT_ROOT_TARGETS[@]}"
run_logged "$GRH_AUDIT_CHECKOUT" root-endpoint-types-and-axioms.log elan run "$GRH_ROOT_TOOLCHAIN" lake \
  --no-cache --keep-toolchain env lean -Dpp.explicit=true -Dpp.universes=true \
  -Dpp.fullNames=true "$GRH_AUDIT_CHECK_FILE"
if [[ $GRH_AUDIT_FULL == 1 ]]; then
  run_logged "$GRH_AUDIT_CHECKOUT" full-ipra-axiom-audit.log elan run "$GRH_ROOT_TOOLCHAIN" lake \
    --no-cache --keep-toolchain --rehash build +IPRADerivations.Checks.Axioms
fi
run_logged "$GRH_AUDIT_SOURCE" source-build.log elan run "$GRH_SOURCE_TOOLCHAIN" lake \
  --no-cache --keep-toolchain --rehash build "${GRH_AUDIT_SOURCE_TARGETS[@]}"
run_logged "$GRH_AUDIT_SOURCE" source-five-theorem-axioms.log elan run "$GRH_SOURCE_TOOLCHAIN" lake \
  --no-cache --keep-toolchain env lean scripts/PrintAxioms.lean

printf '\nCommands completed. Review the printed types and axiom lists in %s\n' "$GRH_AUDIT_LOGS"
printf 'This checks existing declarations; it does not discharge the GRH receiver premise.\n'
