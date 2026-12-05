# Shortening and simplifying `IPRADerivations`: unified guide

Consolidated from six independent agent reviews of `pra/Derivations/Lean/IPRADerivations`,
deduplicated, cross-checked against each other, and re-checked against the current tree.

| | |
|---|---|
| Compiled on | 5 December 2026 |
| Reports' baseline | `9ec3ee5e98eb` (all six reviews pinned this commit) |
| Re-checked against | `235775e2f` (`main`, 51 commits later) |
| Tree at re-check | 7,437 Lean files, 1,226,741 physical lines (was 7,398 / 1,221,179 at the pin) |
| Toolchain | Lean 4.32.0, Mathlib `v4.32.0` (`81a5d257c8e4`) |

**What "re-checked" means here.** Static checks only: every supplied patch was tested with
`git apply --check` at `235775e2f`, every hash-guarded script's blob hashes were compared, and the
factual claims (counts, anchors, existing helpers) were recomputed from source. **Nothing was
compiled for this guide** — the checkout has no `.lake` directory. Compilation evidence quoted
below is the reporting agent's own, at the pinned commit.

## How to read the evidence tags

| Tag | Meaning |
|---|---|
| **[C]** | The reporting agent compiled the *actual changed module(s)* on Lean 4.32.0 and checked axioms. |
| **[P]** | A standalone prototype or copy compiled; the real module was not rebuilt. |
| **[S]** | Source-level proposal with exact replacement text; never elaborated. |
| **[D]** | Design proposal; no replacement text. |
| **✔HEAD** | Patch applies / anchors and blob hashes still match at `235775e2f`. |

Reports are cited as **R1–R6** (Appendix A maps them to the archives).

---

## 1. Summary

All six reviews reach the same strategic conclusion, and it is worth stating first because it
rules out most of the tempting large designs:

> The library already has the right architecture — an explicit object calculus, proof-producing
> tactics (`ipra_subst`, `ipra_congr`, `ipra_ring`/`ipra_lc`/`ipra_le`, `ipra_ind`/`ipra_qfind`),
> and since 5 December `Core/BinderTactics`. The work is **adoption of what exists plus a few
> narrow gap-fillers**, not a new proof language. Every proposal keeps `Γ ⊢[PRAAx] φ` as the
> statement and changes only how its proof is written.

Concretely, the reviews plus re-checking yield the following queue. Line figures are source lines
net of any helper that must be added.

| # | Work package | Net lines | Evidence | Sources |
|---|---|---:|---|---|
| WP‑01 | `body_term_at`: 12 unary congruence steps → one `ipra_congr` | −56 (−11.2 KB) | [C] ✔HEAD | R1 |
| WP‑02 | Kerr–Newman `frac_poly` suffix wrappers | −406 in one file; ≈ −2,000 across 23 files | [S] ✔HEAD | R5 (+ R4, R6); extended here |
| WP‑03 | Reuse the two private helpers in `RetainedCharacterPerronGRHEndpoint` | −60 | [S] ✔HEAD | R2 |
| WP‑04 | `Prf.and_iff` + `ZT.derivable_eq_iff` views, two clients | −11 | [C] ✔HEAD | R2 |
| WP‑05 | Hoist `Grid.subst_scalarAt` (30 private copies) | ≈ −100 | found by R1 (2 copies); 30 verified here | R1; extended here |
| WP‑06 | Name the two character-multiplicativity formulas | −24 | [P] ✔HEAD | R3 |
| WP‑07 | `GaussianNamedDampingPowerFrozen`: `ipra_eqSubst` ×3, shared `factor_positive_left` | −10 | [P] ✔HEAD | R3 |
| WP‑08 | Binder-tactic pilots outside Smith (≈ 12 declarations, 9 files) | ≈ −40 | [S] ✔HEAD (one [P]) | R1, R3, R4, R5, R6 |
| WP‑09 | `ipra_congr`: `Matrix.cons_val` instead of 28 lookup lemmas, one macro branch | −7 | [P] ✔HEAD | R3 (+ R1, R4, R5, R6) |
| WP‑10 | Collapse duplicated macro branches in Core | ≈ −60 | [D] | R3, R4, R5, R6 |
| WP‑11 | Harden `ipra_enter` diagnostics; fix QF default | +3 | [S], needs re-anchoring | R3, R4, R5, R6 |
| WP‑12 | One `Syn.subst_up_shift`; repair `Core/Permutation` → `Fermat` import | up to −60 | [P], **patch must be changed** (§4.1) | R3 |
| WP‑13 | `eqSubstPairs`: vector formula transport | pilot only | [S] | R1, R4, R6 |
| WP‑14 | Branch entry for `Prf.orE` | pilot only | [S] | R4, R6 |
| WP‑15+ | Design-level items (views, single-source plans, mesh record, …) | unmeasured | [D] | §5, Tier C |

**Honest sizing.** The concrete, already-written edits total roughly 2,400 lines, about 0.2 % of
the tree, and four fifths of that is WP‑02. The larger lever is the *pattern* behind WP‑08: the
three historical binder commits removed 1,346 client lines from 39 modules at a cost of 329 lines
of infrastructure (34.5 lines per migrated module, in deliberately chosen boilerplate-heavy
modules). §7 lists where that pattern still occurs. No report forecasts a whole-library
percentage, and none should be inferred.

**Two proposals are defective as written** and must not be applied unchanged: R3's scope patches
(duplicate declaration, §4.1) and R5's optional Core macro cleanup (triggers a known macro bug,
§4.2).

---

## 2. Ground rules (unanimous across the six reviews)

### 2.1 Preservation contract

For a proof-only refactor, **the theorem's full elaborated type and every definition appearing in
it stay fixed; only the proof term changes.** Specifically:

1. Same name, theory (`PRAAx`), context, premises, quantifier order, variable dimension, conclusion.
2. Same primitive-recursive programs, witness terms, clocks, denominators, pairing layouts —
   *literally*, not up to semantic equivalence. A reassociated sum or a "sufficiently large" clock
   is a mathematical change and gets its own review with explicit compatibility theorems.
3. Axiom policy unchanged: only `propext`, `Quot.sound`, `Classical.choice`.
4. Keep three notions of equality apart: Lean equality of syntax (`rfl`, `Syn.subst …`), an object
   derivation `Γ ⊢[PRAAx] s ≐ t`, and semantic equality of denotations. Only the first two can
   justify an edit; never use host `rw` on `PTm` terms in place of the object equality rule.
5. Quantifier-free side conditions are real. Naming a formula with `abbrev` does not make it `QF`.

### 2.2 Things not to do

- Do not prove the Lean-ℕ statement and present it as the object derivation.
- Do not reflect object implication as a host function. `(Γ ⊢ φ ⋏ ψ) ↔ (Γ ⊢ φ) ∧ (Γ ⊢ ψ)` is valid;
  `(Γ ⊢ φ ⟶ ψ) ↔ ((Γ ⊢ φ) → (Γ ⊢ ψ))` is **not** (R2 gives the countermodel).
- Do not use `Classical.choose` to replace an explicit clock or witness because the audit allows
  `Classical.choice`.
- Do not add definitions to the global `simp` set, raise `maxHeartbeats`, or change transparency to
  make a shortened proof pass.
- Do not unfold `Syn.shift` in the same `simp` call as `Syn.subst_inst_shift` / `subst_repl_shift`,
  and do not unfold a folded head that a later lemma must recognise (history: `1fa343cc`,
  `e4bff661`, `63d07a48`).
- Do not delete closed-endpoint wrappers or public helper names (`vec6_5` … `vec12_11`,
  `subst_up_shift'`, …) to save lines; keep aliases until a client inventory says otherwise.
- Do not add imports to `Core/Basic` or other hot modules casually: it invalidates most of the
  library. `BinderTactics` was deliberately kept standalone.
- Do not mass-rewrite. Lexical counts (§7) are candidate finders, not rewrite lists.

### 2.3 Acceptance gates for every commit

1. **Source diff**: only intended declarations changed; theorem headers byte-identical for
   proof-only edits.
2. **Build** the changed module, then its reverse-import closure, then the two merge gates:
   ```sh
   lake build IPRADerivations
   lake build IPRADerivations.Checks.Axioms
   ```
   The second target is needed explicitly — the umbrella does not import the audit module.
3. **Statement preservation** is *not* covered by the axiom audit. Compare elaborated types of
   affected public declarations before/after (R5 ships an untested `APISnapshot.lean`; at minimum
   `#check` the changed names in both trees).
4. **Negative tests** for any tactic change (wrong context/theory carry, non-`Prf` carry, wrong
   arity, trailing universal, duplicate names).
5. **Measure honestly**: `net = client lines removed − new shared lines − integration lines`.
   Source size, elaboration time, and proof-term size are three different quantities; claim only
   what was measured.

Keep infrastructure changes and bulk migrations in separate commits so a regression is
attributable.

---

## 3. What already exists (do not re-invent)

| Module | Provides |
|---|---|
| `Core/Header` | `open_ipra`, `export_ipra` |
| `Core/SubstCommand` | `ipra_subst f` → `@[simp] subst_f` for `PTm`/`ZT`/`Fm PTm` arguments |
| `Core/CongruenceTactic` | `EqPair`, `eqCongrPairs`, `ipra_congr t with [...] (using [...])?` |
| `Core/InductionTactic` | `ipra_ind`, `ipra_qfind`, `ipra_ind_simp`, `ipra_simpa_inst` |
| `Core/BinderTactics` | `ipra_enter`, `ipra_elim`, `ipra_qfind_upto`, `ipra_qfind_at`, `ipra_step`, `ipra_eqSubst`; `Prf.hyp2/hyp3/wk2/wk3`; `qfIndUpTo_of_eq`, `qfInd_of_eq` |
| `Core/Quotient`, `Core/Tactic`, `Core/LinearCombination`, `Core/CertificateTactics` | `Q Γ`, `Q.exact`, `ipra_ring`, `ipra_lc`, `ipra_le`, `ipra_zle`, `ipra_norm`, `ipra_defs` |
| `Core/Pairing` | `pairVector`, `pairVectorField_eq`, `subst_pairVector_eq`, `toPR_pairVector_eq` |
| `Core/SumOrder`, `Foundations/ProductSumDomination` | bounded-sum comparison, constant body, weighted pairs |
| `Foundations/RealizerLoop` | `Code`, `Laws`, `fold_sound`, `fold_stable` |
| `Algebra/QuadraticTowerMultiplicationHeight` | `TowerLaw` / `PairedTowerLaw` (schema-as-record precedent) |
| `ConciseIPRA/Deduction` | `Prf.substWeaken`, `Prf.weaken (Γ ⊆ Δ)`, `Prf.subst`, `Prf.shift`, `Prf.trans`, `Prf.allOpen`, `Prf.eqSubst1`, `Prf.eqCongr` |
| `ConciseIPRA/Lindenbaum` | generic `Syn.subst_up_shift`, `Syn.subst_repl_shift` (see §4.1) |

**Adoption is already moving.** Between the pin and `235775e2f` the owner migrated two more
families (`0da8b1171`: 10 `HeckeColength/Residue` modules; `12f56b212`: Superelliptic/Covers and
Vandermonde) and hardened diagnostics (`58cb32628`). `ipra_enter` went from 54 occurrences in 36
files to 158 in 67. The reports' "barely adopted" framing is already out of date; their
*technique* is not.

---

## 4. Corrections and conflicts found while merging the reports

Read this section before applying anything.

### 4.1 R3's `Core/Scope` patches declare a name that already exists — blocking

R3 proposes a new `Core/Scope.lean` containing

```lean
namespace LeanProofs.ConciseIPRA.Syn
theorem subst_up_shift {T : ℕ → Type} [Syn T] {n m : ℕ} (σ : Fin n → T m) (t : T n) :
    subst (up σ) (shift t) = shift (subst σ t) := …
```

`ConciseIPRA/Lindenbaum.lean:30` **already declares exactly this constant**
(`LeanProofs.ConciseIPRA.Syn.subst_up_shift`, generic over `Syn`, same statement).
`AnalyticNumberTheory/GRH/Primes/Bounds/ProductBounds.lean` imports `ConciseIPRA.Lindenbaum`, and
the umbrella imports both it and `Core.Permutation`. With either scope patch applied, the umbrella
and `Checks/Axioms` would fail at import with a duplicate-declaration error. R3 compiled only
`Scope` + `Permutation` in isolation, where the collision is invisible.

**Corrected plan** is WP‑12: move the existing lemma down into `ConciseIPRA/Syntax.lean` (its proof
needs only `subst_shift`, `shift_subst`, `up_succ`, all in `Syntax.lean`), delete it from
`Lindenbaum.lean`, and add no new module. R3's dependency analysis and its `Permutation` edit
remain valid.

### 4.2 R5's optional Core macro cleanup triggers the bug R1 reproduced — do not apply

R5's `propose.py --only core` rewrites the list-less macro branches to forward to the list branch
with an empty list:

```lean
| `(tactic| ipra_congr $t with [$hs,*]) => `(tactic| ipra_congr $t with [$hs,*] using [])
| `(tactic| ipra_ind_simp)             => `(tactic| ipra_ind_simp [])
```

R1 found, with a compiled reproducer (`prototype/expected_failures/EmptyUsing.lean`), that an
explicit `using []` on `ipra_congr` currently fails with `unsupportedSyntax` while omitting the
clause succeeds. The list branches are written `simpa [$ls,*, fixed₁, …]`; the likely cause
(inferred from the source, not run here) is the `$ls,*,` splice leaving a dangling separator when
`ls` is empty. Every macro in Core with a `[$ls,*, …]` branch shares that shape: `ipra_ind_simp`,
`ipra_qfind`, `ipra_elim`, `ipra_qfind_upto`, `ipra_qfind_at`, `ipra_eqSubst`, `ipra_norm`,
`frac_poly`, `ipra_simpa_inst`.

R5's cleanup would therefore route **every** list-less `ipra_congr` call (≈ 2,400 sites) and every
`ipra_ind_simp` through the failing path. The correct single-branch form puts fixed rules first
and uses an optional splice, exactly as R3's congruence patch does (WP‑09, WP‑10).

### 4.3 Already done upstream since the pin

| Proposed by | Proposal | Status at `235775e2f` |
|---|---|---|
| R5 §3.1(3), R6 §5.3(2) | `ipra_step`: reject name lists of length ≠ 1, 2 | Done in `58cb32628` |
| R5 §3.1(4), R6 | The `try simp` tail of `ipra_enter` | Replaced in `58cb32628` by `simp (config := { failIfUnchanged := false })`; the opt-in strict mode both ask for is still a proposal (WP‑19) |
| R6 `pilot_refactor.py` | Two edits to `Core/BinderTactics.lean` | Hash guard now refuses the file; first edit still wanted (WP‑11), second obsolete |
| R3, R4, R5, R6 | Check the discarded `isDefEq` results in `ipra_enter` | **Still open** — `BinderTactics.lean:142–145` |

R4 is the only report that noticed `58cb326`.

### 4.4 The arity-12 "ceiling" of `ipra_congr` is not real

The `vec6_5 … vec12_11` table stops at twelve, and R5 (like R3's own working notes) describes
replacing it as what lets the tactic "handle arity 13 and beyond". R1 **compiled** a 13-argument
use against the unchanged tactic, and R3's final paper retracts the ceiling after compiling
arities 0–20 with `Matrix.cons_val`. So WP‑01 needs nothing new, and WP‑09 is maintenance (remove
a hand-kept table), not a capability unlock.

### 4.5 Overlapping proposals for the same site — pick one

| Site | Alternatives | Recommendation |
|---|---|---|
| `BornStability.stability_at` | R2 `inline_bridge_refactor.patch` (views) vs R2 `structural_pilot.patch` (`ipra_struct`) | Views. They are [C], add 8 lines of lemma, and save lines net; the tactic pilot is +143 net. Do not stack the two patches. |
| `RuntimeAdjacentPermutationSwap.tuple_range` | R4: `ipra_enter [hi] with [hP, hj]`; R6: same plus `using [RuntimePermutationWords.subst_range, subst_swapTuple]` | Try R6's (explicit rules) first; R4's is the fallback. One edit, not two. |
| Scope law | R3 `scope_phase1.patch` vs `scope_centralization_proposal.patch` | Neither as written (§4.1). |
| Conjunction destructuring | R2 `Prf.and_iff` + `obtain`; R2 `ipra_struct`; R2 notes `ipra_destruct`/`ipra_fact`/`ipra_pack`; R4 `facts3` / `ipra_facts`; R1 `ipra_unpack` / `GuardView` | `Prf.and_iff` first (WP‑04). It is one lemma, uses stock Lean, and subsumes `facts3` and the destructuring tactics for right-nested certificates. Revisit a tactic only if a pilot shows `simp only [..., Prf.and_iff] at h` unfolding too much. |
| Disjunction branches | R4 `orE_of_imp`; R6 `branch_of_imp` + `ipra_branch` | R6's shape (it plugs into the existing `refine .orE h ?_ ?_`). |
| Prefix weakening | R6 `wkPrefix` (new induction) | One line from the existing rule: `h.weaken (List.subset_append_right Δ Γ)`. No new induction needed. |
| Geometry certificates | R5 wrapper macro; R4, R6 external table generator | Wrapper first (WP‑02). Generator only if new tensor computations are planned. |

### 4.6 Claims that understate what is there

- **`subst_scalarAt`**: R1 reports the lemma duplicated in two modules. It is a `private theorem`
  in **30** files under `GRH/Primes/Windows`, including the module that defines `Grid.scalarAt`
  (WP‑05).
- **`frac_poly` suffix**: R5 measured one file (207 sites) and named three more as "candidates for
  inspection". Two fixed suffixes cover **1,090 sites in 23 files** (WP‑02).
- **Mesh prefix**: R3 counts the exact 8-line block 15 times in 10 files. Its first line
  (`let N := reportLeftDivisions R J y h`) occurs 78 times in 44 files, so the plan-record pilot
  (WP‑17) has more clients than stated — and more variation to handle.

### 4.7 Smaller notes

- R2 counts `ipra_enter` as 54 in the paper and 68 in its notes; the difference is comment
  masking. Irrelevant now (158 at HEAD).
- R3 found that the default QF argument `(trivial)` of `ipra_qfind_at` fails to elaborate on
  `sum_const_param`; `(by trivial)` works. Covered in WP‑11.
- R1's `ipra_congr_fun` convenience syntax and R2's `ipra_struct` are optional experiments. Neither
  is needed by any work package below.

---

## 5. Work packages

Paths are relative to `pra/Derivations/Lean/IPRADerivations/` unless they start with `ConciseIPRA/`.

### Tier A — local, proof-only, ready now

#### WP‑01 `body_term_at`: one simultaneous congruence — R1 [C] ✔HEAD

`Analysis/Euler/Logarithms/ParameterRates/Compact/GaussianEulerLogarithmicPathCompactRows.lean:53`

The proof builds twelve `Prf.eqCongr1` steps, each restating the 13-argument `point …` on both
sides, then chains them with `eqTrans`. Keep the pair-projection `have`s (`pj zr bd ae bh dn ac et`)
and replace the chain by:

```lean
  ipra_congr
    (point (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
           (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
    with [pj.fstE, .eqRefl i, pj.sndE, zr.fstE, zr.sndE,
          bh.fstE, bh.sndE, dn.fstE, dn.sndE,
          ac.fstE, ac.sndE, et.fstE, et.sndE]
    using [bodyTerm, fixedData]
```

Add `import IPRADerivations.Core.CongruenceTactic`. The proof-vector order *is* the argument
mapping (slot 1 is the untouched index `i`); review it like a function call.

- Result: declaration 76 → 20 lines, 12,133 → 924 bytes; module 181 → 126.
- Evidence: original and replacement each compiled three times under the canonical module name;
  906-module dependency closure built; all 23 declarations of the module audited before/after with
  byte-identical audit logs. Median compile 2.26 s → 1.79 s; `.olean` 537 KB → 275 KB (local, n = 3).
- Apply: `prototype/packed_readback.patch` from R1 (+7 −62).
- Same file, next: `original_local_rows` (line 159) hand-builds a shifted copy of `hs` and enters
  `allI`/`impI` — the `ipra_enter [hi] with [hs] using [...]` shape.
- Same technique elsewhere: `eqCongr1` occurs 162 times in 87 files. Files with a chain worth
  inspecting: `GaussianBinetOscillatoryMatrixCell` (6), `GaussianBinetSecondWeightedSineGrid` (6),
  `GaussianEulerDampedCompactName`, `GaussianEulerLogarithmicCommonTails`,
  `GaussianEulerLogarithmicCutoffSplit`, `GaussianBinetKernelFrequencyGrid`,
  `GaussianBinetLaplaceMomentPrefixes` (4 each). A chain of `k` unary steps repeats the template
  Θ(k²) times; one `ipra_congr` repeats it once.

#### WP‑02 Kerr–Newman fraction certificates: share the derivative-rule suffix — R5 [S] ✔HEAD, extended

Every certificate in the Kerr–Newman files ends

```lean
  derive_imp _ _ (by
    frac_poly R ρ h [Gr_vv, Rvv_n1, Rvv_cd, δr_0, δr_1, δr_2, δr_3,
        δr_4, δx_0, δx_1, δx_2, δx_3, δx_4]
    ring)
```

with the same trailing `δ` rules in the same order. Recount at HEAD:

| Suffix | Rules defined in | Sites | Files | Est. call-site lines saved |
|---|---|---:|---:|---:|
| `δr_0…δr_5, δx_0…δx_5` (12 rules) | `Geometry/KerrNewmanBase.lean` | 647 | 19 | ≈ 1,280 |
| `δr_0…δr_4, δx_0…δx_4` (10 rules) | `Geometry/KerrNewmanIngoingConnection.lean` (ingoing chart), `Geometry/KerrNewmanMaxwell.lean` | 443 | 4 | ≈ 800 |

Largest files: `KerrNewmanIngoingRicci` 207 sites, `KerrNewmanIngoingConnection` 127,
`KerrNewmanRicci` 126, `KerrNewmanIngoingMaxwell` 79, `KerrNewmanRiemann{P,R,T,X}` 72 each,
`KerrNewmanConnection` 56, `KerrNewmanPairMatrix` 50, `KerrNewmanConnectionDerivatives` 40,
`KerrNewmanMaxwell` 30, `KerrNewmanPairProduct{A,B}` 26 each. (The estimator reproduces R5's
figure for the one file R5 measured: 414 vs R5's 413.)

R5's wrapper, written for the ingoing chart:

```lean
/-- Reuse the exact derivative normalization list of the ingoing chart. -/
syntax "ipra_ingoing_ricci_poly" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ipra_ingoing_ricci_poly [$ls,*]) =>
    `(tactic| (frac_poly R ρ h [$ls,*, δr_0, δr_1, δr_2, δr_3, δr_4,
        δx_0, δx_1, δx_2, δx_3, δx_4]; ring))
```

so that each site becomes `derive_imp _ _ (by ipra_ingoing_ricci_poly [Gr_vv, Rvv_n1, Rvv_cd])`.

How to do it:

1. **Pilot exactly as R5 scripted**: `scripts/propose.py --only tensor` on
   `Geometry/KerrNewmanIngoingRicci.lean` (blob hash still matches; the script refuses unless it
   finds exactly 207 sites with the full suffix). Projected 2,677 → 2,271 lines. Build
   `IPRADerivations.Geometry.KerrNewmanIngoingRicci` and its dependents.
2. If the pilot elaborates, **define each wrapper once, next to its `δ` rules** (three defining
   modules above) rather than per client file, give the three wrappers distinct names, and migrate
   the remaining files one per commit.
3. Leave the numerators, denominators, `ZExp` definitions and theorem statements untouched. No
   denominator in the ingoing files contains `Δ`; nothing here may change that.

Risks to check on the pilot: (a) the identifiers `R ρ h` in the macro body are hygienic — fine as
long as nothing after `frac_poly` names them (today only `ring` follows); (b) `δr_0 …` are resolved
where the macro is defined, which is why the wrapper must sit after the rules it names; (c) the
`$ls,*,` splice requires a non-empty list (§4.2) — true at all 1,090 sites, but write the fixed
rules **first** (`[δr_0, …, $ls,*]`) if `simp only` order is immaterial to `ipra_poly`, to be safe.

An alternative with less syntax: tag the chart rules with a dedicated simp attribute and pass the
attribute name in the list. It saves fewer characters per site but adds no macro.

#### WP‑03 Reuse existing endpoint helpers — R2 [S] ✔HEAD

`AnalyticNumberTheory/GRH/Primes/Progressions/RetainedCharacterPerronGRHEndpoint.lean` (557 lines)

Six early wrappers each re-enter the large-range implication, open the divisor binder, introduce
the bounds, name the shifted context and recover the reports. Two `private` theorems later in the
*same file* already package that scaffold: `grh_of_report_inputs` and `transfer_report_inputs`.
Hoist both (unchanged) above the wrappers; five wrappers call the first, `grh_of_reports_at_frontier`
calls the second. A resulting body:

```lean
  apply grh_of_report_inputs (@remainingReportInputs) _ h
  intro k Θ N q hq hN data
  have principal := two_cutoff_certificates_of_remaining q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (reportOrdinalsAccepted_of_left N N q hq data.andE₂.andE₁)
           (reportOrdinalsAccepted_of_left N (two*N) q hq data.andE₂.andE₂)))
```

- Result: six bodies 96 → 36 lines; file 557 → 497. No new helper, no import change.
- Evidence: all 22 theorem headers and both hoisted helpers byte-identical; converter argument
  orders checked by hand. **Not compiled** — the module's import closure is 2,783 modules, so
  schedule this when that closure is already built.
- Apply: R2 `patches/reuse_endpoint_helpers.patch`.
- The endpoint stays conditional on its displayed input premise.

#### WP‑04 Two proved views, then ordinary Lean — R2 [C] ✔HEAD

Add next to the rules they repackage, with **no `[simp]` attribute**:

```lean
-- ConciseIPRA/Deduction.lean, namespace Prf
theorem and_iff : (Γ ⊢[Ax] φ ⋏ ψ) ↔ ((Γ ⊢[Ax] φ) ∧ (Γ ⊢[Ax] ψ)) :=
  ⟨fun h => ⟨h.andE₁, h.andE₂⟩, fun h => .andI h.1 h.2⟩

-- Core/Integers.lean, namespace ZT
theorem derivable_eq_iff {u v : ZT n} : (Γ ⊢[PRAAx] eq u v) ↔ toZ Γ u = toZ Γ v :=
  ⟨toZ_eq, derive⟩
```

Clients:

```lean
-- Analysis/Quantum/Amplitudes/BornStability.lean, stability_at: six projection lines become
  simp only [premises, Prf.and_iff] at h
  obtain ⟨ha, hb, hc, hd, hr, hi⟩ := h

-- Geometry/SphericalCore.lean, core_toZ: the whole 17-line body becomes
  simpa only [core, Prf.and_iff, ZT.derivable_eq_iff, ZT.toZ_add, ZT.toZ_mul,
    ZT.toZ_sub, ZT.toZ_sq, ZT.toZ_natLit, Nat.cast_one, Nat.cast_ofNat] using h
```

- Result: −11 lines / −891 bytes for the four-file patch including both lemmas.
- Evidence: original and changed full modules compile; additive overlay of the two core edits
  compiles; five exports keep `[propext, Quot.sound]`. Not a clean full rebuild — and note that
  `Deduction.lean` and `Core/Integers.lean` sit under almost everything, so the commit triggers a
  near-total rebuild even though the edits are additive.
- Apply: R2 `patches/inline_bridge_refactor.patch` (+12 −23).
- Next candidates (inspected by R2, unmodified): `Geometry/SphericalNapier.right_toZ`,
  `Geometry/SphericalQuadrantal.quad_toZ`, `GaussianRationalNormalization.clearing_congr`,
  `GaussianReciprocalHorner.numerator_unique`, `RotationDoubling.sq_succ`. Screening regex
  `ZT\.toZ_eq.*(\.andE[₁₂]|Prf\.andE[₁₂])` matches 105 lines in 47 files (unchanged at HEAD).
  Skip one-line accessors such as `QuadraticConeOrder.equal_first`.
- Limits: the `obtain` pattern still follows field order; `simp only` works up to defeq and may
  need a `change` where a named predicate must stay folded.

#### WP‑05 Hoist `Grid.subst_scalarAt` — R1, extended here

`AnalyticNumberTheory/GRH/Primes/Windows/SignedGammaWindowSelection.lean:166–170` defines

```lean
def scalarAt (t : PTm 1) (x : PTm n) := Syn.subst (fun _ => x) t

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (t : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt t x) = scalarAt t (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]
```

and 29 other modules in the same directory re-prove the lemma privately (same statement and
proof, bound-variable names differ: `f`, `p`, `a`, `b`, `s`, `t`).

1. Drop `private` in the defining module. Do **not** add `[simp]` in the same commit — the copies
   are used by explicit name today, and a new global simp rule changes downstream normal forms.
2. Delete the 29 copies; where a client opened only `Grid (scalarAt)`, extend the `open` to
   include `subst_scalarAt`.
3. `PrimeRemainderZerothCofinal.at_input` (`scalarAt z (var 0) = z`) is a second candidate for
   the same home if other modules need it (R4).

Expect ≈ −100 lines. Zero mathematical content changes; the only risk is name resolution.

#### WP‑06 Name the character-multiplicativity premises — R3 [P] ✔HEAD

`AnalyticNumberTheory/GRH/Characters/Arithmetic/GroupAlgebraEval.lean` repeats a positive and a
negative multiplicativity premise (two universal binders, two range conditions, double shifts) in
three signatures; `…/Certificates/Reports/CertificateTest.lean` repeats them twice. Introduce two
`abbrev`s whose bodies are the *exact* old formulas:

```lean
(hmP : Γ ⊢[PRAAx] gaCharacterMulPos χp χm q t)
(hmM : Γ ⊢[PRAAx] gaCharacterMulNeg χp χm q t)
```

- Result: −24 lines / −2,601 bytes (526 → 518, 197 → 181).
- Evidence: both formula equalities proved by `rfl` in a standalone file; the two real modules
  were not rebuilt.
- Apply: R3 `patches/character_formula_abbreviations.patch`.
- Keep them `abbrev` (transparent), keep two separate arguments, do not tag them for global
  unfolding, and remember they are universally quantified — not `QF`.

#### WP‑07 `GaussianNamedDampingPowerFrozen` — R3 [P] ✔HEAD

`Analysis/SpecialFunctions/DampingPower/GaussianNamedDampingPowerFrozen.lean`

(a) Three raw `Prf.eqSubst1` sites (lines 51–53, 62–64, 75–77) each carry two copies of the same
normalisation list. With the existing tactic:

```lean
  ipra_eqSubst (sampleGuard (var 0) (Syn.shift E) (Syn.shift T))
    using eq.eqSymm, old [value]
```

137 → 131 lines, −675 bytes including the new `Core.BinderTactics` import. Apply
`patches/frozen_transport_proposal.patch`. 77 further `Prf.eqSubst1` calls in 63 client files are
candidates for the same edit.

(b) `positive_upper` (line 79) re-derives factor positivity by a zero-or-successor split.
`GaussianDominantScalarOrder.factor_positive_left` already proves `1 ≤ a*b ⟹ 1 ≤ a`, and
`RetainedPrincipalReportEulerAverage.left_factor_positive` is a private duplicate of it. Promote
one copy to a small shared order module (not `Core/Basic`), then:

```lean
theorem positive_upper (a b T : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hu : Γ ⊢[PRAAx] le a (T*b)) : Γ ⊢[PRAAx] le one T :=
  factor_positive_left T b (le_trans ha hu)
```

The rule this illustrates (R3): **a repeated mathematical implication gets an ordinary lemma; a
tactic is for regular syntactic transport.**

#### WP‑08 Binder-tactic pilots outside the Smith family — R1, R3, R4, R5, R6

All [S] unless noted; all anchors and blob hashes ✔HEAD. Each is a single declaration.

| File | Declaration | Replacement (sketch) | Lines | Src |
|---|---|---|---|---|
| `Foundations/RuntimeAdjacentPermutationSwap.lean` | `tuple_range` (77–85) | `ipra_enter [live] with [hP, hj] using [RuntimePermutationWords.subst_range, subst_swapTuple]` then the original `lt_congr …` with `live` | 7 → 3 | R4, R6 |
| same | `tuple_preserved` (93–122) | `ipra_enter [hi, hl] with [ps := hP, js := hj]`; drop the hand-written `Δ` | — | R4 |
| `Foundations/RuntimePermutationWords.lean` | `range_at` | `ipra_elim h at i with [hi] using [range]` | — | R4 |
| `Analysis/RationalArithmetic/Fibers/GaussianRationalFiberRightInverse.lean` | `right_inverse` (444–457) | `ipra_enter [rr, cc] with [hd := h, tt := ht] using [List.map_cons, GaussianRationalFiniteRoots.subst_distinct, subst_length, Fin.succ_zero_eq_one]`, keep the final `simpa only` | 10 → 5 | R6 |
| `Analysis/Barnes/Taylor/Grids/Differentiation/FixedCutoff/GaussianBarnesCanonicalFiniteTaylorFirstDerivative.lean` | `rate` (303–314) | `ipra_enter with [hz, hn, hs] using [two, one]`, keep `sh` alias and final `simpa` | 9 → 4 | R6 |
| `Algebra/QuadraticTowerMultiplicationAssociativity.lean` | `local_base`, `local_step` (391–411) | `ipra_enter [hb, hu, hv, hw, hCap, hD, ha, hc, he] with [hL, hComm, hDist, hHeight]` then `exact step_associative … hL hComm hDist hHeight hCap hD ha hc he` | 10 → 4 | R6 |
| `Analysis/Names/Arithmetic/GaussianNameRingLaws.lean` | `point_regular` (37–48), `equivalent_of_envelope` (51–66) | `ipra_enter with [hs := h] using [subst_pointCN]`; `ipra_enter with [hf2 := hf, hg2 := hg, he2 := hEnv] using [subst_pointCN, GaussianValueNormalizerExtensionality.subst_rawDiagonal]` | 21 → 8 | R5 |
| `Foundations/RealizerComposition.lean` | `stack_mono` (58–70) | `ipra_qfind_upto N with (le (stack f (var 0) (Syn.shift x)) (stack g (var 0) (Syn.shift y))) (le_QF _ _) [subst_le, subst_ap2]` | 9 → 6 | R5 |
| same | `subst_ap4` (39–46) | `ipra_subst ap4` — verify generated name, argument order, `@[simp]` | 7 → 1 | R5 |
| `Core/SumOrder.lean` | `sum_const_param` | `ipra_qfind_at N with (… ≐ var 0 * Syn.shift L) (by trivial)` | 11 → 7 | R3 **[P]** |
| `AnalyticNumberTheory/GRH/HeckeColength/LocalArithmetic/HeckeColengthMonicResidueReadback.lean` | `monic_basis_product_vector` (96–131) | six hand-carried derivations + live index → `ipra_enter … with […]` | — | R6 |
| `Analysis/Euler/…/GaussianEulerLogarithmicPathCompactRows.lean` | `original_local_rows` (159) | `ipra_enter [hi] with [hs] using […]` | — | R1 |

Scripts: R6 `code/pilot_refactor.py --only <substring>` (four files, 36 → 16 lines + 4 imports),
R5 `scripts/propose.py --only gaussian|realizer`, R4 `artifacts/pilot_refactor.py`. All are
dry-run by default and refuse a changed blob. Skip R6's `Core/BinderTactics` group (§4.3).

Standing cautions, from the reports and from how `ipra_enter` is implemented:

- `ipra_enter` finishes with full `simp [Fm.shift, Syn.shift, <using>]`, whereas the old proofs use
  `simpa only`. A different normal form is the most likely failure. Repair order: add the old
  `subst_*` rules to `using [...]`; then keep `ipra_enter` and append the old final `simpa only`;
  never loosen the statement.
- With names supplied, `ipra_enter` stops after the last requested implication; with none it peels
  leading universals only. A trailing universal is *not* entered. `rate` and `point_regular` depend
  on this.
- In `local_step` nine `.wk`s and `hyp1`/`.hyp (by simp)` become nine names. This is the clearest
  readability gain in the set — and the place where a wrong name order would silently swap two
  premises of the same type. Check order against the old positional reading.
- Add `import IPRADerivations.Core.BinderTactics` only where it is not already transitive.
- For each family, write the **pointwise** lemma first and the binder wrapper second (R3).

Next families suggested by the reports' sampling (high `Syn.shift` / `.wk` density, zero
`ipra_enter` at the pin): `Probability/SampleMedianPmf`, `Combinatorics/CoefficientLogConcave`,
`Analysis/Series/Basel/BaselCore`, `MinkowskiRationalBoxes`, `QuarticCharacter` (216 `.wk`),
`GaussianRationalMonicReconstruction`. R6's ranking score for choosing more is in §7.

### Tier B — small infrastructure with wide reach

#### WP‑09 `ipra_congr`: generic vector lookup, one branch — R3 [P] ✔HEAD (consensus of R1, R4, R5, R6)

`Core/CongruenceTactic.lean` keeps 28 `rfl` lemmas (`vec6_5 … vec12_11`) and names all 28 in each
of two macro branches. Mathlib's `Matrix.cons_val` simproc (`Mathlib/Data/Fin/VecNotation`) already
reduces a numeric index into a `![…]` literal at any arity. R3's replacement:

```lean
macro_rules
  | `(tactic| ipra_congr $t with [$hs,*] $[using [$ls,*]]?) => do
      let pairs ← hs.getElems.mapM fun h => `((⟨_, _, $h⟩ : LeanProofs.IPRA.EqPair _))
      let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
        | some ls => ls.getElems
        | none => #[]
      if pairs.isEmpty then
        return ← `(tactic| simpa [Matrix.cons_val, $extra,*] using
            LeanProofs.IPRA.eqCongrPairs $t ![])
      `(tactic| (
          have step := LeanProofs.IPRA.eqCongrPairs $t ![$pairs,*]
          simpa [Matrix.cons_val, $extra,*] using step))
```

- The `have step := …` is deliberate: R3 found direct `simpa … using eqCongrPairs …` fragile on
  numeral-weighted templates even at arity 2.
- Fixed rule first, user rules after: this also removes the empty-`using []` failure (§4.2).
- Keep all 28 public lemmas for now; file goes 104 → 97 lines.
- Evidence: compiled under a **fresh tactic name** at arities 0, 1, 6, 12, 13, 20 plus an explicit
  unfolding case; seven named tests report only `propext`, `Quot.sound`. The public command was
  never swapped and no client was rebuilt.
- Rollout: land under a new name, convert a handful of real callers (include WP‑01's 13-argument
  call and a caller whose template contains an operation kept opaque until its `subst_` law
  fires), then replace the implementation of `ipra_congr`. This touches ≈ 2,440 call sites in
  1,284 files by construction, so it needs the full build.
- Apply: R3 `patches/generic_congruence_phase1.patch` (it edits the public command directly — use
  it for the second step, not the first).

#### WP‑10 One implementation per optional argument list — R3, R4, R5, R6 [D]

The same two-or-four-branch duplication appears across Core:

| Macro | File | Branches now |
|---|---|---|
| `ipra_ind_simp` | `Core/InductionTactic.lean` | 2 (22-rule list twice) |
| `ipra_ind`, `ipra_qfind` | same | 4 each |
| `ipra_elim` | `Core/BinderTactics.lean` | 4 |
| `ipra_qfind_upto`, `ipra_qfind_at` | same | 4 each |
| `ipra_eqSubst` | same | 2 |
| `ipra_norm` | `Core/LinearCombination.lean` and `Core/CertificateTactics.lean` | 2 + 2 (same base list four times) |
| `frac_poly` | `Foundations/FormalDerivation.lean` | 2 |

`ipra_step` already shows the target shape: one rule with `$[with [$cs,*]]? $[using [$ls,*]]?`.
Collapse each macro to one rule that takes the optional list, builds the rule array in the macro
body (or writes fixed rules first), and emits a single tactic. **Do not** forward to
`… using []` / `… []` (§4.2).

For `ipra_norm` R3 suggests a registry instead of a literal list: `register_simp_attr ipra_eval`
alongside the existing `ipra_defs`; Core registers the `Q.mk` / ring-map / `ZT.toZ` rules, the
certificate layer adds `sl_def`, `zsl_def`, `ZT.toZ_sumFin`; one macro runs
`simp only [ipra_defs, ipra_eval, user…]`. Keep the light import boundary — a module needing only
`ipra_lc` must not have to import the order-certificate layer. Before switching, compare old and
new normal forms on a natural equation, an integer equation, a slack inequality, and a finite-sum
certificate.

Preserve each macro's existing mode: `ipra_ind_simp` is `simp only`; the binder tactics use full
`simp`. Sharing a rule list must not silently turn one into the other (R5).

Value here is single-sourcing, not size (≈ −60 lines).

#### WP‑11 Harden the binder tactics — R3, R4, R5, R6 [S]

All four reports independently flag `Core/BinderTactics.lean:142–145`:

```lean
          if let (some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', _, ctx', _]) :=
              (valTy.getAppFn.constName?, valTy.getAppArgs) then
            discard <| isDefEq ax' origAx
            discard <| isDefEq ctx' origCtx
          return (id, valExpr)
```

Not a soundness issue (the kernel still checks the result), but a wrong carry fails later and
obscurely. R6's replacement, which still fits the HEAD source:

```lean
          match valTy.getAppFn.constName?, valTy.getAppArgs with
          | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', _, ctx', _] =>
            unless ← isDefEq ax' origAx do
              throwError "ipra_enter: carried derivation {id.getId} has the wrong theory"
            unless ← isDefEq ctx' origCtx do
              throwError "ipra_enter: carried derivation {id.getId} has the wrong outer context"
          | _, _ => throwError "ipra_enter: {id.getId} is not an object-language derivation"
          return (id, valExpr)
```

Before making it strict, build every current `ipra_enter` client: R5 and R6 both warn that a carry
whose context is only resolved later may rely on today's lenient order. Include expected and
actual context in the message if cheap.

Also in this package:

- **QF default.** `ipra_qfind_upto` / `ipra_qfind_at` default the QF proof to the term `(trivial)`.
  R3 hit a call (`sum_const_param`) where that fails to elaborate against `P.QF` while
  `(by trivial)` succeeds. Add that call as a regression, then change the default to
  `(by trivial)`; keep the explicit-argument form.
- **Document stopping semantics** of `ipra_enter` in its docstring (see WP‑08 cautions). A later
  explicit-spine form is optional; do not change current behaviour.
- **Reject duplicate names** among newly introduced premises (intentional reuse of a carried name
  stays legal).
- **Regression file** (there is none under `Core/` or `Checks/` today): renamed carry, empty carry list, mismatched theory
  and context, non-`Prf` carry, 0/1/2/3 step names, interleaved `∀`/`→`, trailing universal,
  a synthetic 4-universal/9-implication spine, a folded predicate needing a user lemma, failed
  equality transport, missing QF evidence. R6's `code/BranchTactics.lean` has a ready interleaved
  capture-avoidance example.

#### WP‑12 One `Syn.subst_up_shift`; repair the `Permutation` import — R3, corrected (§4.1)

The identity `subst (up σ) (shift t) = shift (subst σ t)` is proved 20 times under
`IPRADerivations` (`subst_up_shift`, `subst_up_shift'`, `subst_under`, `shift_under`,
`up_shift`, …; 8 private; list in R3 `data/patterns/scope_duplicates.json`), and once generically
in `ConciseIPRA/Lindenbaum.lean`. `Core/Permutation.lean` imports
`AnalyticNumberTheory/ModularArithmetic/Fermat` solely to open `subst_up_shift'`.

1. Move the generic lemma from `ConciseIPRA/Lindenbaum.lean` to the `Syn` section of
   `ConciseIPRA/Syntax.lean` (next to the `Fm` analogue `shift_subst_up`). Same name, same
   namespace, so existing users of the `Lindenbaum` version are unaffected. Do not create
   `Core/Scope.lean`.
2. In `Core/Permutation.lean`: drop the `Fermat` import and the `open … (subst_up_shift')`, import
   `IPRADerivations.Core.SubstCommand` directly (it was previously transitive), and change the two
   `ipra_subst invAll […]` / `ipra_subst retAll […]` arguments to `Syn.subst_up_shift`. R3 compiled
   exactly this module body ([P]); `prod_perm`, `prod_perm_bounded`, `fiber` keep the allowed
   axioms. Internal import closure of `Permutation`: 36 → 18 modules (static count; not a build
   time claim).
3. Build `Permutation`'s reverse-import closure: consumers that relied on `Fermat` arriving
   transitively need their own import.
4. Replace the 20 local proofs. Public names become one-line aliases; private ones are deleted
   with their call sites updated. Check, per copy, whether it carried `[simp]` and keep the
   attribute on the alias.

Because step 1 edits `Syntax.lean`, everything rebuilds once. R3's broader patch, which keeps all
20 names as wrappers, is net **+9** lines; the reduction only appears as private copies and aliases
are retired.

#### WP‑13 Vector formula transport `eqSubstPairs` — R1, R4, R6 [S]

`ipra_congr` covers terms; `ipra_eqSubst` covers formulas but only one variable. The missing piece
is a one-line specialisation of the primitive rule (R4's `prototypes/ProofHelpers.lean`, uncompiled):

```lean
def eqPairOf {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : EqPair Γ := ⟨a, b, h⟩

theorem eqSubstPairs (φ : Fm PTm k) (v : Fin k → EqPair Γ)
    (h : Γ ⊢[PRAAx] φ.subst (fun i => (v i).lhs)) :
    Γ ⊢[PRAAx] φ.subst (fun i => (v i).rhs) :=
  Prf.eqSubst φ (fun i => (v i).lhs) (fun i => (v i).rhs) (fun i => (v i).eq) h

theorem eqSubstPairs_of_eq (φ : Fm PTm k) (v : Fin k → EqPair Γ) {src dst : Fm PTm n}
    (hs : φ.subst (fun i => (v i).lhs) = src) (hd : φ.subst (fun i => (v i).rhs) = dst)
    (h : Γ ⊢[PRAAx] src) : Γ ⊢[PRAAx] dst :=
  hd ▸ eqSubstPairs φ v (hs.symm ▸ h)
```

- Home: `Core/CongruenceTactic.lean` (it owns `EqPair`).
- Pilot: `Analysis/Optimization/Aggregates/AggregateOptimization.lean`, `mapContract_at` (79–106) —
  a 10-variable `Prf.eqSubst` with two explicit substitution vectors and a `fin_cases` proof, where
  four of the ten variables are unchanged (`.eqRefl`). R1 points at the `RealizerLoop` congruence
  lemmas as a second site.
- Candidates: 231 non-unary `Prf.eqSubst` uses in 198 client files.
- A tactic front end (`ipra_eqSubsts template with [...] from raw using [...]`) should wait until
  the lemma has paid for itself in two or three clients. An inferring `ipra_rw` is lower priority
  still (needs occurrence selection and capture-avoiding traversal).

#### WP‑14 Branch entry for `Prf.orE` — R4, R6 [S]

Much of the remaining `Prf.hyp0` / `.wk.wk` lives in `orE` branches, not under binders. One adapter
lets `ipra_enter` serve there too (R6 `code/BranchTactics.lean`, uncompiled):

```lean
theorem branch_of_imp {p q : Fm PTm n} (h : Γ ⊢[PRAAx] p ⟶ q) : p :: Γ ⊢[PRAAx] q :=
  h.wk.impE Prf.hyp0

macro_rules
  | `(tactic| ipra_branch $p $[with [$cs,*]]? $[using [$ls,*]]?) =>
    `(tactic| (refine LeanProofs.IPRA.branch_of_imp ?_
               ipra_enter [$p] $[with [$cs,*]]? $[using [$ls,*]]?))
```

It is `step1_of_all` without the quantifier, so it belongs beside it in `BinderTactics`.

- Pilot: `RuntimeAdjacentPermutationSwap.tau_range` (nested `eq_or_ne` splits; R4 gives a full
  candidate in `ProofHelpers.lean`), and `Analysis/Observation/Certificates/ZeroObject.branches`
  (`laws.andE₂.andE₁.wk.wk`).
- Existential elimination is **not** another branch: `Prf.exE` extends the arity and shifts the
  conclusion. Separate design, separate tests.

### Tier C — design-level; pilot before committing

Each item below has a named first target and an exit test. None has a written, checked
replacement.

#### WP‑15 Named access to recurring certificates — R1, R2, R4

Positional chains such as `harmon.andE₂.andE₂.andE₂.andE₂.andE₁` force the reader to reconstruct
which position means which fact, and break whenever a conjunction is reordered. 733 chains of four
or more `.andE₂` exist in 350 files. Escalate only as far as needed:

1. **Local names once** (after WP‑04: `simp only [..., Prf.and_iff] at h; obtain ⟨…⟩ := h`).
2. **Accessor theorem next to the producer** when several modules read the same field. First
   target: `GaussianEulerIntegrationByPartsProductStep.lean`, where
   `h.andE₁.andE₂.andE₁.andE₁.andE₂` (denominator positivity of `source`) recurs five times —
   a `source_denominator_positive` lemma.
3. **`Prop` view structure** with `ofPrf` / `toPrf` conversions only for a stable contract with
   many consumers. Fields are object derivations, never propositions about evaluations; the terms
   are parameters of the view. `ipra_enter … with [...]` transports `Prf` values, not records, so
   carry the original conjunction through the binder and build the view inside.

Largest single target: `PrimeRemainderZerothCofinal.computed_first_node` (169-line declaration,
47 `by simpa only`, chains over `roots`, `harmon`, `guards`, `cuts`).

Exit test: the original conjunction can be rebuilt from the named parts, and the count includes
the accessors.

#### WP‑16 One source for a computed schedule — R1, R4

`AnalyticNumberTheory/GRH/Primes/Windows/PrimeRemainderZerothCofinal.lean`: `plan` (lines 74–101)
computes ≈ 26 intermediate terms and returns a six-field `Plan`; `computed_first_node`
(117–151) retypes most of them, then proves 18 `rfl` readback aliases. Changing one precision
expression means editing two places.

- Keep the public six-field `Plan`. Add a **private**, proof-free schedule (record or namespace
  functions) of the supplied inputs; derive `plan` by selecting its six outputs; let the proof say
  `let Q := schedule …` and use `Q.horizon`, `Q.namePrecision`, ….
- Preserve every expression literally, including association, and the dependency order (centre and
  cap independent of the later denominator; name precision from working precision and the
  requested bound). Do not replace a clock by a maximum of "sufficient" clocks.
- Exit test, kept while developing:
  ```lean
  example : newPlan grid q d J r cutoffReq gridReq nameReq
          = oldPlan grid q d J r cutoffReq gridReq nameReq := by rfl
  ```
- Do not tag the schedule for global unfolding. If definitional behaviour matters to downstream
  clients, leave `plan` alone and add a private proof-facing view plus a comparison lemma (R4).
- Smaller first step: factor only the precision and denominator/grid chains.

#### WP‑17 Computed mesh record — R3

The 8-line prefix

```lean
let N := reportLeftDivisions R J y h
let M := reportHeightDivisions R
let lo := computedBinTable J R false
let hi := computedBinTable J R true
let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
  (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
let S := meshDenominator N M
```

occurs verbatim 15 times in 10 modules (principal and nonprincipal residue families); its first
line occurs 78 times in 44 files. Introduce a transparent record and one constructor
`computedMesh …` from **all** original inputs (including section-level `mask`, `chargeBody`,
`chargeDenominator`), with projection equations by `rfl` and a componentwise substitution law
(`ipra_subst` does not generate record transport today — that is real work).

- Pilot on two neighbouring principal/nonprincipal modules, starting from
  `Contours/Residues/RetainedPrincipalMarkedResidue.lean` (60–71).
- The record must be *computed*; fields must not become free theorem parameters. A generic lemma
  over an arbitrary plan is fine internally, but the endpoint still constructs the canonical plan.
- Exit test: `G.denominator = meshDenominator N M` by `rfl`, old statements kept as wrappers,
  total diff counted with constructor and transport laws.

#### WP‑18 Layout-driven packed readback — R1, R6

After WP‑01, `GaussianEulerLogarithmicPathCompactRows` still states its balanced pair tree three
times: in `fixedData` (encoder), `bodyTerm` (decoder paths), and the readback proof. `Core/Pairing`
solves this for right-nested `pairVector` only. Generalise to an explicit binary layout
(`leaf` / `pair`), with `pack`, `field`, and `Γ ⊢ z ≐ pack L x ⟹ Γ ⊢ field L z i ≐ xᵢ` by
structural recursion over `fstE`/`sndE`. Do **not** convert the balanced packet to right-nested —
that changes the encoding. Exit test: the layout expands definitionally to the existing `fixedData`
and its projections to `bodyTerm`.

R6's "codec descriptor" idea (a host record of encoder, shape predicates, readback and
substitution lemmas, passed explicitly — no typeclass search) is the same direction for the Smith
and rational-arithmetic tuples; first target `monic_basis_product_vector`.

#### WP‑19 Normalisation as an explicit interface — all six

The reports agree on the diagnosis (four overlapping normalisers plus per-call lists, and history
showing failures from doing the right rewrite in the wrong phase) and on the phases:

| Phase | Does | Leaves folded |
|---|---|---|
| Scope transport | `up`, `inst`, `repl`, shifts on known syntax; `inst_zero`, `subst_inst_shift`, `repl_zero`, `subst_repl_shift` | mathematical operations, PR programs |
| Substitution through heads | push `subst` through registered `subst_f` laws | named sums, products, clocks, predicates |
| Readback | record projections, `scalarAt`, packed vectors, local aliases | evaluator bodies |
| Arithmetic | `ipra_ring` / `ipra_lc` / `ipra_zle` / `ipra_norm` as today | non-algebraic atoms |

Steps, in order: (1) WP‑10 — share the rule lists that are literally duplicated; (2) give
`ipra_subst`-generated lemmas an **additional** dedicated simp attribute while keeping `[simp]`;
(3) add an **opt-in** strict mode to the binder tactics that uses only that set and reports
residual substitutions; (4) only then consider changing any default. Each rule oriented one way
(substitution moves toward variables); no inverse pairs; no definition unfolding. Regression cases
come straight from `1fa343cc`, `e4bff661`, `63d07a48`, `81371083`.

#### WP‑20 `ipra_subst` extensions — R3, R4, R5, R6

- Immediate, no new feature: replace hand-written `@[simp] theorem subst_f … fin_cases i <;> rfl`
  lemmas with `ipra_subst f` where the shape fits (WP‑08's `subst_ap4` is the template). 79 such
  proofs in 61 client files. Verify name, argument order and attribute each time.
- Classify `Fin k → A n` (with `k` independent of the dimension) pointwise, to cover `Vec`/`Mat`
  in `Core/LinearAlgebra`.
- Fail loudly on a dimension-dependent argument of unsupported type instead of carrying it
  unchanged; never substitute into a fixed `PTm 1` schema argument.
- Optional declaration bundle (definition + substitution law + congruence law), proved, never
  assumed.
- Test matrix (R5): 0, 1, 4, 12, 13 term arguments; `PR k` arguments; formulas; integer terms;
  vectors; one must-fail dependent argument; one implicit argument that must survive.

#### WP‑21 Shared finite-budget lemmas — R5, R6

`PrimeRemainderNamedMeshClock.exponential_at_mesh_precision` derives three componentwise caps from
`p + (t + u) ≤ C` by chains of `le_add_right` / `le_add_left` / `le_trans`. R5's candidate:

```lean
theorem floor_caps3 (p t u C : PTm n) (h : Γ ⊢[PRAAx] le (p+(t+u)) C) :
    Γ ⊢[PRAAx] le p C ⋏ (le t C ⋏ le u C) := …
```

and R6 sketches the weighted version (`0 ≤ eᵢ ≤ cᵢ ⟹ Σ wᵢeᵢ ≤ Σ wᵢcᵢ` with explicit clearing
denominators). **Count identical uses first**; introduce the lemma only for a pattern that recurs
with the same association. Preserve exact denominators, cofinality and independently computed
cutoffs. R5's counter-example of what *not* to flatten: `PrimeRemainderRationalTerminal`, whose
private `drop_terminal` and `close (positive : Bool)` already factor the real duplication.

#### WP‑22 Remaining designs, lowest priority

| Idea | Source | Note |
|---|---|---|
| Ordered elimination spine `ipra_use h [at i, with hi, at j, with hj]` | R4, R6 | Process one connective at a time, normalising between steps; keep one-binder `ipra_elim` as the fast path. |
| Invariant helper `ipra_inv i => …` that shifts listed parameters | R5, R6 | Require an explicit parameter list; never infer by textual replacement of `N`; keep the `QF` proof explicit. |
| Template inference for `ipra_congr` | R5 | Reify both sides, reject ambiguous matches; explicit template stays available. |
| Fused context transport via `Prf.substWeaken` | R4 | Benchmark only; current iterative construction is the baseline. |
| `ipra_struct [seeds]` goal-directed conjunction/prefix tactic | R2 [C] | 147 lines; two-client pilot is **+143** net. Hold until WP‑04/15 show a gap it fills. |
| Certificate table generator for tensor files | R4, R5, R6 | After WP‑02; justified only by new tensor computations; generated statements must match existing names and types. |
| Contributor example of the target proof shape | R3 | Pointwise lemma → named predicate → binder wrapper → explicit certificate. Cheap, and prevents new modules re-introducing the scaffolding. |

---

## 6. Suggested order

1. **Independent, local, compiled or trivially safe:** WP‑01, WP‑05, WP‑06, WP‑07.
2. **Largest mechanical win:** WP‑02 pilot on `KerrNewmanIngoingRicci`, then the family.
3. **Binder pilots:** WP‑08, a few declarations per commit; note which needed a `simpa only` tail —
   that list is the input WP‑19 needs.
4. **Core, one rebuild each, in this order:** WP‑11 (diagnostics, with its regression file) →
   WP‑09 (under a fresh name, then swap) → WP‑10. Batch WP‑04 and WP‑12 step 1 into the same
   rebuild window, since both touch `ConciseIPRA`.
5. **Expensive closure:** WP‑03 when the GRH endpoint closure is built anyway.
6. **Gap-fillers with a pilot each:** WP‑13, WP‑14.
7. **Design pilots:** WP‑15 → WP‑16 on `PrimeRemainderZerothCofinal`; WP‑17 on two residue modules;
   the rest as need arises.

Rebase cost matters: `GRH/Primes/Windows` grew by 33,130 lines between the relocation commit and
the pin and is still the active frontier. Prefer stable subgraphs (Geometry, Foundations, Algebra,
Smith) for bulk work, and keep edits to frontier files small.

---

## 7. Where the same patterns still occur (HEAD `235775e2f`)

Lexical counts over code (comments not masked here; treat as ±1 %). Candidate finders only.

| Pattern | Occurrences / files (clients) | Points at |
|---|---:|---|
| `ipra_enter` | 141 / 66 | adoption so far |
| `ipra_elim` / `ipra_step` / `ipra_eqSubst` | 34 / 22 · 13 / 13 · 6 / 5 | adoption so far |
| `ipra_qfind_upto` / `ipra_qfind_at` | 17 / 17 · 2 / 2 | adoption so far |
| raw `qfIndUpTo` | 138 / 126 | `ipra_qfind_upto` |
| raw `PRA.qfInd` | 164 / 133 | `ipra_qfind_at` (e.g. the 7-line `prefix_error`, three identical copies) |
| `Prf.eqSubst1` | 77 / 63 | `ipra_eqSubst` (WP‑07a) |
| `Prf.eqSubst` (vector) | 231 / 198 | WP‑13 |
| `eqCongr1` | 162 / 87 | WP‑01 technique |
| `.wk` chains ≥ 3 | 1,223 / 378 | `ipra_enter`, WP‑14 |
| `.shift.shift…` on a proof | 1,041 / 488 | `ipra_enter … with [...]` |
| `refine .allI` | 3,853 / 2,199 | `ipra_enter` (many are fine as they are) |
| `.andE₂` chains ≥ 4 | 733 / 350 | WP‑04, WP‑15 |
| `ZT.toZ_eq` with a projection | 105 / 47 | WP‑04 |
| manual `subst_*` by `fin_cases i <;> rfl` | 79 / 61 | `ipra_subst` (WP‑20) |
| `frac_poly` | 1,213 / 34 | WP‑02 |

R6's transparent ranking score for picking modules, to be combined with fan-out (start with
high score, few importers):

```
S = #Syn.shift + #.wk + 3·#.allI + 5·#qfIndUpTo + 2·#(simpa only)
```

### Textually identical declarations

A scan for declarations whose whitespace-normalised text is identical in three or more files finds
103 groups, ≈ 780 lines if every group collapsed to one copy. **Identical text is not identical
meaning** — many refer to same-named module-local definitions — so each group needs a look.
The ones worth opening first:

| Declaration | Copies | Where | Likely action |
|---|---:|---|---|
| `subst_scalarAt` | 30 | `GRH/Primes/Windows` | WP‑05 |
| `subst_field` (`:= subst_pairVectorField σ k x i`) | 15 | `HeckeColength/{Carry,Residue,Smith}` | Use `subst_pairVectorField` directly, as earlier cleanup commits did for other local `field` wrappers |
| `localLaw`, `local_congr`, `forward_all`, `forwardSyntax`, `forward_formula`, `forward_zero`, `localSyntax`, `local_formula`, `towerLaw`, `atHeight`, … | 6 each (≈ 130 lines) | `Algebra/QuadraticTowerMultiplication{Associativity,Commutativity,Distributivity,Height,Unit,Zero}` | Same `TowerLaw` instantiation scaffold per property; candidate for a section-level generator or a stronger `TowerLaw` API (R6 suggests extending `TowerLaw` rather than adding recurrences) |
| `program_at` (`toPR_eq` readback one-liner) | 7 + 6 + 4 | `Analysis/Polynomials`, `Algebra` | Fine as is unless a generic `toPR` readback lemma absorbs them |
| `widen` | 8 | `Analysis/Barnes` | `source` is defined per module — check whether the eight refer to one definition |
| `weight_nonneg` / `weight_nonnegative` | 5 + 3 | `GRH/Contours`, `GRH/Evaluators` | Host-level lemma; hoist next to `weight` if it is one definition |
| `modulus_shift` | 5 | `GRH/Characters/Tables` | Hoist |
| `polarity_bit` | 4 | `Analysis/Stirling/Binet/Oscillatory` | Hoist |
| `subst_changedIndex` | 4 | `GRH/ChangedLevel` | Hoist next to `changedIndex` |
| `prefix_error` | 3 | Barnes / Gamma | `ipra_qfind_at` |

---

## Appendix A. The six reports

| | Archive | Title | Could compile? | Distinctive contribution |
|---|---|---|---|---|
| R1 | `ipra_lean_simplification_review.zip` | *Shorter Lean Code, the Same iPRA Derivations* | Yes — 906-module closure, 3× before/after, module-wide audit | WP‑01; arity-13 works; `using []` bug; named access; single-source plan; layout readback |
| R2 | `ipra_lean_simplification.zip` | *Less Bookkeeping, Same Derivations* | Yes — full client modules + overlay | WP‑04 views; WP‑03 endpoint reuse; `ipra_struct` prototype with negative tests |
| R3 | `ipra_simplification_review (2).zip` | *Shorter Lean, Stable iPRA Statements* | Yes — prototypes and one full revised module | WP‑06, 07, 09, 12; mesh record; normalisation phases; QF-default bug; honest "+9 lines" accounting |
| R4 | `ipra_simplification_review (1).zip` | *Proof Engineering for IPRADerivations* | No (no Lean, no clone) | `eqSubstPairs`; `orE_of_imp`; noticed `58cb326`; schedule sharing; elimination stream |
| R5 | `ipra_refactoring_review.zip` | *Reducing Boilerplate in a Large iPRA Derivation Library* | No | WP‑02 Ricci wrapper; Gaussian/realizer pilots; `floor_caps3`; API-snapshot idea |
| R6 | `ipra_simplification_review.zip` | *Shortening IPRADerivations without changing the calculus* | No | Four binder pilots with exact text; `ipra_branch`; diagnostics patch; ranking score |

Agreement matrix (● proposes, ○ mentions):

| Theme | R1 | R2 | R3 | R4 | R5 | R6 |
|---|:-:|:-:|:-:|:-:|:-:|:-:|
| Wider adoption of `BinderTactics` | ● | ● | ● | ● | ● | ● |
| Generic vector lookup in `ipra_congr` | ● | | ● | ● | ● | ● |
| Check `isDefEq` results in `ipra_enter` | | | ● | ● | ● | ● |
| Phased / registered normalisation | ● | ● | ● | ● | ● | ● |
| Conjunction naming / destructuring | ● | ● | | ● | | |
| Vector formula transport | ● | | | ● | | ○ |
| `orE` branch entry | | | ○ | ● | | ● |
| Multi-step elimination | | | | ● | | ● |
| `ipra_subst` extensions | ○ | | ● | ● | ● | ● |
| Single-source computed plan / mesh | ● | | ● | ● | | |
| Shared clock/budget lemmas | ○ | ○ | | | ● | ● |
| Geometry certificates | | | | ● | ● | ● |
| Hoist identical small lemmas | ● | | ● | ○ | | |
| Packed-layout / codec interface | ● | | | | | ● |

## Appendix B. Supplied artefacts and their status at `235775e2f`

| Artefact | Report | Applies at HEAD | Compiled by its author |
|---|---|:-:|---|
| `prototype/packed_readback.patch` | R1 | ✔ | module, 3× |
| `patches/inline_bridge_refactor.patch` | R2 | ✔ | both clients + overlay |
| `patches/structural_pilot.patch` | R2 | ✔ (alternative to the previous one) | both clients |
| `patches/reuse_endpoint_helpers.patch` | R2 | ✔ | no |
| `patches/character_formula_abbreviations.patch` | R3 | ✔ | `rfl` checks only |
| `patches/frozen_transport_proposal.patch` | R3 | ✔ | small regression only |
| `patches/generic_congruence_phase1.patch` | R3 | ✔ | under a fresh tactic name |
| `patches/scope_phase1.patch` | R3 | ✔ textually, **do not apply** (§4.1) | `Permutation` in isolation |
| `patches/scope_centralization_proposal.patch` | R3 | ✔ textually, **do not apply** (§4.1) | no |
| `scripts/propose.py` groups `tensor`, `gaussian`, `realizer` | R5 | ✔ hashes match | no |
| `scripts/propose.py` group `core` | R5 | ✔ hashes match, **do not apply** (§4.2) | no |
| `code/pilot_refactor.py`, four client files | R6 | ✔ hashes match | no |
| `code/pilot_refactor.py`, `Core/BinderTactics.lean` | R6 | ✘ file changed in `58cb32628` | no |
| `artifacts/pilot_refactor.py` (`tuple_range`) | R4 | ✔ hash matches | no |
| `prototypes/ProofHelpers.lean` | R4 | n/a | no |
| `code/BranchTactics.lean` | R6 | n/a | no |
| `prototype/Congruence*.lean`, `Point13Readback.lean` | R1 | n/a | yes |
| `lean/Structural.lean`, `StructuralTests.lean` | R2 | n/a | yes |
| `prototypes/architecture/*.lean`, `prototypes/patterns/*.lean` | R3 | n/a | yes |

The patches that are safe to stack touch disjoint files.

## Appendix C. What was and was not verified for this guide

Verified by reading or recomputing at `235775e2f`:

- All nine patches apply cleanly; ten of eleven script hash guards match (the exception is
  `Core/BinderTactics.lean`).
- `Core/BinderTactics.lean` and `Core/CongruenceTactic.lean` read in full: the discarded `isDefEq`
  results, the already-fixed `ipra_step` arity check, the 28 lookup lemmas and both macro branches
  are as described.
- `KerrNewmanIngoingRicci`: 207 complete `frac_poly … ring` sites, all with the 10-rule suffix;
  family counts in WP‑02.
- `Syn.subst_up_shift` exists in `ConciseIPRA/Lindenbaum.lean`, is reachable from the umbrella via
  `ProductBounds`, and has the same fully qualified name as R3's proposed lemma.
- `Prf.and_iff`, `ZT.derivable_eq_iff`, `eqSubstPairs`, `orE_of_imp`, `branch_of_imp`, `wkPrefix`
  do not exist yet; `Prf.weaken`, `Prf.substWeaken` do.
- Duplicate counts for `subst_scalarAt`, the mesh prefix, `factor_positive_left`, and the pattern
  table in §7.

Not verified: **no Lean was run.** In particular the diagnosis of the `using []` failure (§4.2) is
inferred from R1's reproducer plus the macro source, and every [S] and [D] item is exactly as
strong as its author's evidence.
