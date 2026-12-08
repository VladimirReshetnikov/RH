# ConciseIPRA artifact intake record

Back to [Artifacts README](README.md) and [ConciseIPRA README](../README.md).

## Intake record

Twenty-six archives `ipra_<name>_2026-11-10.zip` were delivered to
`docs/drafts/` on 2026-11-10, in three rounds of twenty, three and three, and
filed here on the same day.

- **Filed (22):** the packages listed above, each under its `<name>`.
- **Discarded (4):** `flat_computation`, `affine_arity`, `arity_calculus` and
  `affine_supply`. Each is a checker-size step on the native scalar core with
  no mathematics of its own, and each is superseded in its coordinates by
  `certified_zero` and its successors. The compact rule inventory of
  `affine_supply` is restated above.
- **Not filed from the kept packages:** the nested ZIP archives of earlier
  drafts carried by `constructed_computation`, `scalar_successor`,
  `successor_seed_completion` (nine each, under `sources/`) and
  `counter_congruence` (ten, under `reference/`); the LaTeX build logs; and
  two checksum ledgers. All of these, and the discarded archives, remain in
  the repository history under `docs/drafts/`.
- Two delivered CSV files with CRLF line endings are kept byte for byte by
  [`.gitattributes`](../.gitattributes). File manifests inside the packages
  describe the delivered archives, so they also list the files not filed.
- The packages' Python scripts were not executed during the intake. The
  frozen comparison sources inside the packages are copies of checkers from
  earlier drafts of this same series, under the repository's MIT-0 licence.

A second delivery of six archives arrived in
[`docs/incoming/`](../docs/incoming/) on 2026-11-10 and was filed on 2026-11-11:
`direct_closure` (two different packages under one archive name; the second
is filed as `direct_closure_qprogress`), `guarded_core`, `register_graph`,
`scope_and_closure` and `source_dispatch`. These respond to the Lean
formalization below. Not filed: their frozen copies of this repository's own
Lean sources (byte-identical to the pinned commits), three checksum ledgers
and one reproduction log. The archives remain in the repository history.
Their scripts were not executed.

A third delivery of six archives arrived in `docs/incoming/` on 2026-11-11
(commit `df07a9111c`) and was filed the same day: `deterministic_auxiliary`,
`guarded_orbit`, `guarded_source`, `mirror_guard`, `protected_core` and
`reversal_core`. They respond to the kernel with equational transport and
`zprf_iff_nprf`. Not filed, as before: fifty frozen copies of this
repository's Lean sources and three checksum ledgers. The proposed module
`Artifacts/reversal_core/formalization/Reversal.lean` is kept as delivered; its
compiled form is `Lean/ConciseIPRA/NativeReversal.lean`.

A fourth delivery of four archives arrived on 2026-11-11 (commits
`ed0d9a32d7`, `b1f7e85b3f` and `7669726207`) and was filed the same day:
`compact_update`, `one_context`, `kernel_refinement` and `uniform_progress`.
They respond to the third delivery and to `NativeReversal`. Not filed:
sixteen frozen copies of this repository's Lean sources and two checksum
ledgers. The proposed modules
`Artifacts/one_context/lean/*.lean` are kept as delivered.

A fifth delivery of two archives arrived on 2026-11-11 (commit `42a48d2f04`)
and was filed the same day: `one_sided_transport` and `validated_core`. Not
filed: thirty-nine frozen copies of this repository's Lean sources and one
checksum ledger. The proposed module
`Artifacts/one_sided_transport/formalization/NativeOneSided.lean` is kept as
delivered; `NativeOneContext` and `NativeMinimal` prove its theorems.

A sixth delivery of three archives arrived on 2026-11-11 and 2026-11-12 and
was filed on arrival: `canonical_recursors`, `checked_refinement` and
`validated_presentation`. Not filed: four frozen copies of this repository's
Lean sources and three checksum ledgers.

A seventh delivery of six archives arrived on 2026-11-11 (commit
`11be5aabc6`) and was filed the same day: `diagonal_guard`,
`initializer_equality`, `scope_kernel`, `target_closure`, `template_free` and
`zero_normal`. Not filed: fifty-five frozen copies of this repository's Lean
sources, three checksum ledgers and five build logs. The delivered module
`Artifacts/zero_normal/formal/ZeroNormalization.lean` compiled unchanged and
is `Lean/ConciseIPRA/ZeroNormalization.lean`.

Since 2026-11-12 an arrival is integrated directly into the article: its
mathematics into the chapter where it belongs, deduplicated, and its
executable part into `Artifacts/<package>/`; a checker that a smaller one
supersedes under the same input contract is deleted. The first such
delivery (commit `42fba2a76a`) was `constantfree` (chapter "Canonical and
counter-aware recursors"; compact checkers in "Certificates and checkers"),
`three_field` ("Certificates and checkers") and a second write-up of
`progress_independence` ("Obstructions", with its census under
`Artifacts/progress_independence/second_writeup/`). The next ten arrivals
(`502_scope_audit`, `backward_replacement`, `checker_refinement`,
`guarded_register`, `immediate_application`, `refinement`,
`retained_premises`, `scope_and_frontier`, `single_binder`,
`verified_refinements`) went the same way, into the chapters "The base
theories" (the one-binder universal), "Refinements of the eight rules"
(backward replacement), "Canonical and counter-aware recursors" (guarded
registers) and "Certificates and checkers" (the rest); 21 more checker files
they supersede were deleted. With it, 83 superseded
checker files were deleted from `Artifacts/` (the list is in the size
section of the chapter "Certificates and checkers").
On 2026-11-13 `conditional_image`, `coverage_constancy`, `coverage_obstruction`,
`homogeneous_discharge` and `validated_arity_refinement` went the same way, into the
chapters "Certificates and checkers" (the strict envelope is now 317/356/597;
`conditional_image` re-delivers two programs of `prefix_conditional`), "Discharge of a
witness and restricted equality rules" (coverage does not replace the comparison
equation; literal-zero transport with the equivalence rules stays incomplete) and
"Clause calculi" (the
three-rule homogeneous presentation); one checker they supersede and four re-delivered
copies of earlier superseded checkers were deleted.
Later that day `checked_reduction` and `validated_three_field` lowered the strict
envelope further, to 306/348/589 (and the compact node record to 255, chapter
"Certificates and checkers"); fifteen checker files they supersede, with their
byte-identical copies and three compressed copies, were deleted.
The seven arrivals of the evening of 2026-11-13 went into "Certificates and checkers"
(`304_token_refinement`, `neutral_modes`, `scope_phase`, `composition_and_dummy_slots`:
strict envelope 302/340/584, shifted compact byte record 460, and a padding-slot
completeness obstruction of the sorted grammar), "Introduction without a supplied
witness" (`equational_transport`: Back on equations only, answering `wit:q:ab-back`) and
"Obstructions" (`induction_boundary`, `frontier_church`); fifteen checker files they
supersede, seven compressed copies and eight re-delivered copies of earlier superseded
checkers were deleted.
The next seven (`validated_phase`, `nontraditional_inputs`, `exact_bindings`, `exact_masks`,
`intrinsic_validation`, `names_and_scopes`, `shared_witness_bundles`) went into "Certificates
and checkers" (strict envelope 300/337/580; exact, actual-binding and sequent-input
contracts), "Introduction without a supplied witness" (equation-only aliases with one
naming scheme, and why the scheme is needed) and "Discharge of a witness and restricted
equality rules" (root conversion with a shared witness); twenty-six checker files they
supersede and two compressed copies were deleted.
The last five of the day (`exact_threshold`, `local_validation`, `retained_validation`,
`structural_parameters`, `reconstructed_introduction`) went into "Certificates and checkers"
(exact contract with the `true` alias 303/338/582, the padded variant 288/331/556, the
shifted strict contract 299/335/583, and opaque fresh names from finite trees) and
"Introduction without a supplied witness" (an introduction whose matrix is reconstructed
from the premise proof); seven superseded checker files were deleted.
Then `checker_research`, `scope_free_audit`, `stack_clock` and `composition` went into
"Certificates and checkers" (exact contract with the `true` alias 303/338/576, fresh names
printed from the visible proof data, a scope derived from the packet stack) and "The base
theories and their bridge", which now has a section on two alternative bases: forward
iteration with tail induction (from `local_validation`) and the binder-free calculus `PF` of
programs on environments with surjective pairing (from `composition`), each bi-interpretable
with iPRA; the stack-clock checker, superseded on delivery, was deleted.
The repository's own `Artifacts/mutation_audit/` searches the single-step reductions of a checker
against the delivered streams; it found that one two-token reduction of the 239-token stream
checker passes every delivered test and is unsound, with a 19-packet certificate of a false goal
(chapter "Certificates and checkers", `cert:prop:discharge-fresh`).
`checked_presentation`, `context_phase`, `crossed_uniqueness`,
`frontier_review`, `inferred_major`, `orbit_closure`, `progress_independence`
and `smaller_envelope` arrived on 2026-11-12 (commits `1c5ecfe518`,
`57aeafc84b`, `4326b27399`) and were filed on arrival. Not filed: six frozen
Lean copies, three logs, one checksum ledger, three build transcripts that
carry paths of the machine that produced them, twenty-one generated data
files larger than 300 kB (13.7 MB in all), and two censuses of this
corpus's own Python checkers (2,769 files under `audit/blobs` and
`reference/research_census`); all remain in the delivered archives in the
history of this repository.
`conditional_copy`, `newest_parameter`, `no_witness`, `parameter_witness`,
`single_constructor` and `uniform_raw` arrived earlier on 2026-11-12 (commit
`b16ed1b06e`) and were filed on arrival (eighteen frozen Lean copies and two
checksum ledgers not filed).
`deterministic_introduction`, `evaluation_discharge`, `one_body`,
`parameter_intro` and `uniform_recursion` arrived earlier on 2026-11-12 (commit
`9f9545f5ff`) and were filed on arrival (twenty-two frozen Lean copies and two
checksum ledgers not filed).
`clause_discharge`, `deterministic_opening`, `first_instance`,
`inferred_witness`, `prefix_clauses` and `substitutive_discharge` arrived
before them and were filed on arrival (sixteen frozen Lean copies, three logs and two
checksum ledgers not filed).
`clause_contexts`, `clause_guards`, `mirror_core`, `seed_evaluation`,
`uniform_binding` and `witness_discharge` arrived before them and were filed on
arrival (nine frozen Lean copies, three logs and two checksum ledgers not
filed). `clausal_single_evaluation`, `clausal_two_case`,
`deterministic_specialization`, `parameter_substitution`, `uniform_clauses`
and `variable_substitution` arrived after those below and were filed on
arrival. Not filed: sixteen frozen Lean copies, four logs, one checksum ledger,
and eighteen generated proof certificates of `clausal_single_evaluation`
larger than 300 kB each (13 MB in all; they remain in the delivered archive in
the history of this repository).
`computation_normal`, `counter_evaluation`, `reduced_clause_calculus`,
`rootfree_clausal` and `uniform_step` arrived last and were filed on arrival
(three frozen Lean copies, four logs and checksum ledgers not filed).
`full_normalization` arrived before them and was filed on arrival.
`equality_from_iteration`, `raw_clausal` and `reflexive_base` arrived before it
and were filed on arrival (seventy-nine frozen Lean copies and two logs not
filed). `clausal_canonical` and `scalar_uniqueness` arrived after these and were
filed on arrival (two frozen Lean copies and one checksum ledger not filed).
`computational_equality` arrived later the same day and was filed on arrival;
four frozen copies of this repository's Lean sources and one build log are
not filed.

