# Lean validation recipe — not a record of successful execution

`CheckExistingEndpoints.lean` prints types and transitive axioms for relevant **existing** source declarations. It proves none of their remaining mathematical premises. It is source-inspected but was not elaborated during preparation of this report.

The two projects have separate toolchains and Mathlib lock files. The script never installs toolchains, updates manifests, resets a repository, or downloads caches. It checks the exact source revision and local dependency revisions before executing any build.

Print the intended commands:

```bash
bash verification/reproduce_lean_checks.sh /path/to/RH --source-bridges
```

With the pinned local tools and dependencies already installed, execute the targeted builds and type/axiom queries:

```bash
bash verification/reproduce_lean_checks.sh /path/to/RH --source-bridges --execute --logs /path/to/check-logs
```

The recipe is a compilation/axiom-query recipe. It is **not** independent kernel replay. For replay, use a checker compatible with each pinned Lean toolchain and validate the actual final theorem closure once that theorem exists. Record the checker version, command, input revision and output. The standalone project's documentation records checks of an upstream edition; those are not checks of the future iPRA result.

`artifacts/CompletionContract.lean` is an additional conditional interface specimen. It keeps its missing uniform input as a theorem argument. Compiling it would verify the adapter's type, not prove GRH in iPRA.

The principal query list deliberately includes all three distinct interfaces: scorer acceptance (`principalAt`), proof-level root clearance, and the exact finite `leftCertificateBit`. The current source supplies implications from the certificate bit to clearance and then scorer acceptance. Do not reverse them without an additional theorem.
