import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCloseEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCoverLower

/-!
# `RiemannIPRA.RH` from the exclusion of roots of the principal split at a higher stage

Notation of `CutTransferCut` and `CutTransferCloseEndpoint`: `n = t + 100` (`cutoff`),
`T = reportLT n`, the cutoffs `y ∈ {n, 2n}`, `J = reportJT 1 y`, `g = gapExponent T`
(`separationPrecision T − 1`, `32·T ≤ 2^g`), and the distance `15/(8·2^g)` (`gapDenominator T`),
the planar distance of the chart separation `2^(−g)` on the chart `c + (15/8)·w`.

The cut transfer (`CutTransferCut.cut_transfer`) has four named hypotheses. Three are derived:

* `TablesClose` and `SizeRoom` for every stage not below the pinned one
  (`CutTransferCloseRoot.tables_close_at_root`, `CutTransferCloseSize.size_room`, from the
  closeness of the stored principal tables of two stages, `StageClosenessPoint`);
* `LowerAwayFromRoots` for the stage of a length term `L ≥ T`
  (`CutTransferCoverLower.lower_away_from_roots`, from the counted margin), with exactly the
  constants of `CutTransferCloseEndpoint`: the separation `15·(8·2^g) ≤ 8·15·2^g` is an equality
  and the condition on the numerator is `CutTransferCloseSize.margin_fits`.

Here the two are joined, so that ONE hypothesis remains at each cutoff.

## Results

* `lower_at_length`: `LowerAwayFromRoots` at the stage of a length term `L ≥ reportLT n₀`, at the
  distance `15/(8·2^g)` and with the bound `marginNumerator/marginDenominator`
  (`1/2^E − 1/2^(2(k′+1))`), for arbitrary terms `n₀`, `y`, `q`;
* `root_exclusion_of_high_stage_cut`, `marked_cut_of_high_stage_cut`: the root exclusion and the
  cut of the pinned stage from `HighStageCut` at the stage of `L` alone;
* `rh_of_high_stage_cut`: **`[] ⊢[PRAAx] RiemannIPRA.RH` from `HighStageCut` at the cutoffs `n`
  and `2n`**, each at the stage `reportSplitStage 1 J Lᵢ` of an arbitrary length term
  `Lᵢ ≥ reportLT n`. The length terms are free: nothing bounds them from above.

Not proved here: `HighStageCut` itself, i.e. that every root of the principal split of modulus 1
at the stage of `Lᵢ` that lies in the report rectangle enlarged by `15/(8·2^g)` has
`Re ρ ≤ 1/2 + 1/(16T) − 15/(8·2^g)`. The enlarged rectangle reaches `Re ≤ 2 + 15/(8·2^g)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferFinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardCut (markedCut)
open RHRootGuardExclusion (RootExclusion)
open CutTransferCut (HighStageCut LowerAwayFromRoots pinnedStage)
open CutTransferCloseSize (gapExponent marginNumerator marginDenominator margin_fits stage_monotone)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive root_exclusion_of_high_cut
  marked_cut_of_high_cut rh_of_high_length)
open CutTransferCoverLower (lower_away_from_roots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **`LowerAwayFromRoots` at the stage of a length term `L ≥ reportLT n₀`**, at the distance
`15/(8·2^g)` and with the bound of `CutTransferCloseEndpoint`. -/
theorem lower_at_length (n₀ y q L : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hTL : Γ ⊢[PRAAx] le (reportLT n₀) L) :
    LowerAwayFromRoots Γ n₀ y q (reportSplitStage q (reportJT q y) L) (num 15)
      (gapDenominator (reportLT n₀))
      (marginNumerator q (reportJT q y) (reportLT n₀) (reportSplitStage q (reportJT q y) L))
      (marginDenominator q (reportJT q y) (reportLT n₀) (reportSplitStage q (reportJT q y) L)) :=
  lower_away_from_roots n₀ y q L (num 15) (gapDenominator (reportLT n₀))
    (gapExponent (reportLT n₀))
    (marginNumerator q (reportJT q y) (reportLT n₀) (reportSplitStage q (reportJT q y) L))
    hn₀ hq hy (le_trans (report_length_paid n₀ hn₀) hTL) (gap_denominator_positive _) hTL
    (le_congr (by unfold gapDenominator; ipra_ring) (.eqRefl _) (le_refl _))
    (margin_fits n₀ y q _ hn₀ (stage_monotone q (reportJT q y) (reportLT n₀) L hTL))

/-- **The root exclusion of the pinned stage from the cut of a higher stage alone.** -/
theorem root_exclusion_of_high_stage_cut (n₀ y q L : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hTL : Γ ⊢[PRAAx] le (reportLT n₀) L)
    (excl : HighStageCut Γ n₀ y q (reportSplitStage q (reportJT q y) L) (num 15)
      (gapDenominator (reportLT n₀))) :
    RootExclusion Γ n₀ y q :=
  root_exclusion_of_high_cut n₀ y q _ (num 15) (gapDenominator (reportLT n₀)) hn₀ hq
    (gap_denominator_positive _) (stage_monotone q (reportJT q y) (reportLT n₀) L hTL) excl
    (lower_at_length n₀ y q L hn₀ hq hy hTL)

/-- **The cut of the pinned stage from the cut of a higher stage alone.** -/
theorem marked_cut_of_high_stage_cut (n₀ y q L : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hTL : Γ ⊢[PRAAx] le (reportLT n₀) L)
    (excl : HighStageCut Γ n₀ y q (reportSplitStage q (reportJT q y) L) (num 15)
      (gapDenominator (reportLT n₀))) :
    Γ ⊢[PRAAx] markedCut n₀ y q :=
  marked_cut_of_high_cut n₀ y q _ (num 15) (gapDenominator (reportLT n₀)) hn₀ hq
    (gap_denominator_positive _) (stage_monotone q (reportJT q y) (reportLT n₀) L hTL) excl
    (lower_at_length n₀ y q L hn₀ hq hy hTL)

/-- **`RiemannIPRA.RH` from the exclusion of roots of the principal split at a higher stage.**
At each of the cutoffs `y ∈ {n, 2n}` (`n = t + 100`): a length term `Lᵢ ≥ reportLT n` and the cut
of the stage `reportSplitStage 1 (reportJT 1 y) Lᵢ` with the margin `15/(8·2^g)`. -/
theorem rh_of_high_stage_cut (L₁ L₂ : PTm 1)
    (hL₁ : unitContext ⊢[PRAAx] le (reportLT cutoff) L₁)
    (hL₂ : unitContext ⊢[PRAAx] le (reportLT cutoff) L₂)
    (exclN : HighStageCut unitContext cutoff cutoff one
      (reportSplitStage one (reportJT one cutoff) L₁) (num 15) (gapDenominator (reportLT cutoff)))
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one
      (reportSplitStage one (reportJT one (two*cutoff)) L₂) (num 15)
      (gapDenominator (reportLT cutoff))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have big : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have big2 : unitContext ⊢[PRAAx] le (num 100) (two*cutoff) :=
    le_trans big RHRootGuardEndpoint.cutoff_le_double
  exact rh_of_high_length L₁ L₂ hL₁ hL₂ exclN
    (lower_at_length cutoff cutoff one L₁ big (le_refl one) big hL₁) excl2N
    (lower_at_length cutoff (two*cutoff) one L₂ big (le_refl one) big2 hL₂)

#print axioms lower_at_length
#print axioms root_exclusion_of_high_stage_cut
#print axioms marked_cut_of_high_stage_cut
#print axioms rh_of_high_stage_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferFinal
