# External research reports, 2026-12-10

Three research reports commissioned on 2026-12-10 from an external agent, on the three
inputs that the conditional derivation of `[] ⊢[PRAAx] RiemannIPRA.RH` still assumes.
They are filed here as received. Each was written against commit `161683ec2` of this
repository and without a Lean toolchain: **the Lean files in these directories are
proposals that their authors did not compile**, the Python files are arithmetic
regression checks, and none of the three claims a derivation of RH or of its input.

Nothing in this directory is part of the Lake build, and nothing here is a checked
result. What has been checked in the tree is recorded, as always, in
`pra/Derivations/GRH-CLAIMS.md`; when a statement from one of these reports is adopted,
compiled and committed, its row says so.

| Directory | Question | What the report offers |
|---|---|---|
| [`determinant_audit/`](determinant_audit/README.md) | The main inequality of the determinant branch at the selected cutoff (`T ≤ W + 10·U`; the consumer uses the 11-unit form `scalarAtCutoff11`). | An obstruction audit and a conditional finitary blueprint: a 37-node statement graph (`frontier_nodes.tsv`, `frontier_edges.tsv`, `frontier.svg`), proposed tighter comparisons (`lean/TerminalTightAudit.lean`), a proposed consumer that takes the 11-unit scalar directly, without volume or rank premises (`lean/Scalar11TransferAudit.lean`, `tools/scalar11_route.md`), and a reference-only strengthening (`lean/ReferenceNine.patch.txt`). `tools/AuditDependencies.lean` is a dependency extractor for the reference project; it writes files when elaborated and has not been run. |
| [`effective_twist/`](effective_twist/README.md) | An effective choice of the auxiliary quadratic twist, in the row format the continuation consumes. | A classical effective selection theorem with explicit constants, a finite rational certificate (a bounded first-passing-index search over primes in the class, tested on a fixed auxiliary grid), a proposed derivation strategy, and a proposed claims row (`CLAIM_ROW.md`). `certificate_blueprint.py` is a reference implementation of the test interface on synthetic data. |
| [`finite_landau/`](finite_landau/README.md) | A finite form of Landau's lemma off the real axis with a consistent order of parameter choices. | A design with a two-mesh schedule in which the real precision is chosen last, the final schema and the remaining hypotheses (`interface.md`), and three proposed lemmas (`LandauOffAxisResearch.lean`). `parameter_schedule.py` checks the clock estimate in exact arithmetic. |

The tasks as posed are in the session notes of 2026-12-10; the claims rows
`GRH/Completion/StripGridFinal`, `SegmentContinuationJoin` and `VerticalMassCentre`
describe the state of the tree that the reports address.
