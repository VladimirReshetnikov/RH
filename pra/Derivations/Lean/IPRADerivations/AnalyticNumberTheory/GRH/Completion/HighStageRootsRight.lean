import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRegion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin

/-!
# No root of the principal split in the strip `2 ≤ Re s ≤ 4`, at every stage of the report form

Notation. `q ≥ 1`, `L ≥ 8` and `J` are arbitrary terms, `k = reportSplitStage q J L`,
`R = PrincipalTaylorSplit.roots q J k` the root list of the principal split of the level `q` at
the stage `k`, `T = source q J (k+1)` its table. For an entry `ρ = R_i`: `D = rawDen ρ`,
`P = realPositive J ρ`, `N = realNegative ρ`, `P′ = imagPositive ρ`, `N′ = imagNegative ρ`
(`Re s = (P − N)/D`, `Im s = (P′ − N′)/D`).

`PrincipalRightStripSplitMargin.strip_evaluator_data` gives `|T(z)| ≥ 1/8` at EVERY vertex
`z = centeredVertex J S H i j` with `2S ≤ i ≤ 4S`, `j ≤ 2SH`, `H ≤ J + 8`, for an arbitrary
denominator `S`, at the stage `k` of an arbitrary `L ≥ 8`: the constant does not contain the
stage and there is no stage condition. A canonical point of the strip is such a vertex at its own
denominator (`HighStageRootsRegion.canonical_vertex`), and a listed root has
`|T(ρ)| ≤ 1/2^(2(k+1)) ≤ 1/16` (`CutTransferPoint.principal_root_residual`).

## Results

* `stage_at_least_four`: `4 ≤ reportSplitStage q J L + 1`.
* `strip_lower`: `|T(ρ)| ≥ 1/8` and `|ρ| ≤ anchor J` for a canonical `ρ` with
  `2D + N ≤ P ≤ 4D + N`, `N′ ≤ D·(J+8) + P′`, `P′ ≤ D·(J+8) + N′`
  (`2 ≤ Re s ≤ 4`, `|Im s| ≤ J + 8`).
* `right_root_absurd` (**no root in the right strip**): a listed root with these four
  inequalities derives every formula. No size condition, no condition on the stage beyond its
  form.

This covers the part `2 ≤ Re ≤ 2 + a/G` of the enlarged rectangle of `CutTransferCut.highCut`,
which statements based on `crossingBit` (`Re ≤ 2`) do not reach.

Not proved here: nothing for `1 ≤ Re s < 2` (no stage-uniform lower bound of the table of the
modulus one was found for `1 + δ < Re s < 2` at general ordinates; on the line `Re s = 1` there are
`RHLargeValueMargin.margin_lower` and `CountedDiskPrincipalOrdinateBand.stored_lower_extended`,
under a stage payment `cost·E ≤ 2^(prescribedStage q J L)`). The stage is of the report form, not
an arbitrary term.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedBudget (prescribed_stage_eq)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedRightCrossingSeparation (rightVertexRow)
open ContourCountContradiction (lower_bounded_absurd)
open CutTransferPoint (principal_root_residual)
open HighStageRootsRegion (vertex_coordinates)
open HighStageRootsSmall (stage_readback)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `4 ≤ reportSplitStage q J L + 1`. -/
theorem stage_at_least_four (q J L : PTm n) :
    Γ ⊢[PRAAx] le (num 4) (succ (reportSplitStage q J L)) :=
  le_congr (.eqRefl _) ((stage_readback q J L).eqTrans (prescribed_stage_eq q J L)).eqSymm
    (le_add_left (num 4) _)

/-- **The lower bound of the table at a canonical point of the strip `2 ≤ Re s ≤ 4`,
`|Im s| ≤ J + 8`**: `|T(ρ)| ≥ 1/8`, and `|ρ| ≤ anchor J`. -/
theorem strip_lower (q J L ρ : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hc : Γ ⊢[PRAAx] canonical ρ)
    (left : Γ ⊢[PRAAx] le (two*rawDen ρ+realNegative ρ) (realPositive J ρ))
    (right : Γ ⊢[PRAAx] le (realPositive J ρ) (num 4*rawDen ρ+realNegative ρ))
    (down : Γ ⊢[PRAAx] le (imagNegative ρ) (rawDen ρ*(J+num 8)+imagPositive ρ))
    (up : Γ ⊢[PRAAx] le (imagPositive ρ) (rawDen ρ*(J+num 8)+imagNegative ρ)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) ρ) one (num 8) ⋏
      bounded ρ (anchor J) one := by
  let D := rawDen ρ
  let P := realPositive J ρ
  let N := realNegative ρ
  have half : Γ ⊢[PRAAx] le (D+two*N) (two*P) := by ipra_le! with [left]
  have vc := vertex_coordinates J ρ hc half right down up
  have order : Γ ⊢[PRAAx] le N P := by ipra_le! with [left]
  have ex : Γ ⊢[PRAAx] P ≐ N+rootAbscissa J ρ := eq_add_of_le order
  have hleft : Γ ⊢[PRAAx] le (two*D) (rootAbscissa J ρ) := by ipra_le! with [left, ex]
  have data := strip_evaluator_data q J L D (J+num 8) (rootAbscissa J ρ)
    (rightVertexRow (J+num 8) ρ) hq hL (raw_den_positive ρ) hleft vc.andE₂.andE₂.andE₁
    vc.andE₂.andE₂.andE₂ (le_refl _)
  exact .andI
    (lower_congr (evaluate_congr (.eqRefl _) vc.andE₁) (.eqRefl _) (.eqRefl _)
      data.andE₂.andE₂.andE₁)
    (bound_congr vc.andE₁ (.eqRefl _) (.eqRefl _) data.andE₂.andE₁)

/-- **No root of the principal split in the strip `2 ≤ Re s ≤ 4`, `|Im s| ≤ J + 8`.** A listed
root of the split of the stage `reportSplitStage q J L` in that strip derives every formula. -/
theorem right_root_absurd (q J L i : PTm n) (φ : Fm PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots q J (reportSplitStage q J L))))
    (left : Γ ⊢[PRAAx] le
      (two*rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)+
        realNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (realPositive J (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (right : Γ ⊢[PRAAx] le
      (realPositive J (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (num 4*rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)+
        realNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (down : Γ ⊢[PRAAx] le
      (imagNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)*(J+num 8)+
        imagPositive (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)))
    (up : Γ ⊢[PRAAx] le
      (imagPositive (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))
      (rawDen (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)*(J+num 8)+
        imagNegative (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i))) :
    Γ ⊢[PRAAx] φ := by
  let k := reportSplitStage q J L
  let ρ := entry (PrincipalTaylorSplit.roots q J k) i
  have hc : Γ ⊢[PRAAx] canonical ρ :=
    canonical_coefficient_at (principalRoots q J L) i (principal_roots_canonical q J L hq hL) hi
  have sl := strip_lower q J L ρ hq hL hc left right down up
  have resid := principal_root_residual q J k i (report_split_success q J L hq hL) hi sl.andE₂
  have h16 : Γ ⊢[PRAAx] le (num 16) (unit (two*succ k)) :=
    le_congr (pw_numeral 2 4) (.eqRefl _)
      (unit_monotone (le_trans (stage_at_least_four q J L)
        (by ipra_le! : Γ ⊢[PRAAx] le (succ k) (two*succ k))))
  exact lower_bounded_absurd _ one (num 8) one (unit (two*succ k)) φ (Common.one_le_succ (num 7))
    (unit_positive _) sl.andE₁ resid (by ipra_le! with [h16])

#print axioms strip_lower
#print axioms right_root_absurd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsRight
