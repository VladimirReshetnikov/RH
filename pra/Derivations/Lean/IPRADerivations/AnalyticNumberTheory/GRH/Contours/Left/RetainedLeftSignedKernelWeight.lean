import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftKernelBinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedPoleFold

/-! The original high- and low-bin kernel bounds cover every stored
weight on the exact original signed refined left edge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftSignedKernelWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedLeftBinWeights (weightNumerator weightDenominator subst_weightDenominator)
open RetainedLeftContourFold (weightRows subst_weightRows)
open RetainedLeftKernelBinBounds (actual_left_low_bin_weight actual_left_high_bin_weight)
open RetainedLeftMaskedPoleFold (signedWeightBounds)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportCellTransport (reportIndex)
open RetainedLeftReportCostAggregation (subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedLeftWeightedLocalRows (assignedBinWeight)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem side_weight_at (p k y h J H R N a b A j : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (select : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) (S*D) := by
  intro Q F S L U C D
  let t := quo (reportIndex F j U top) Q
  have bound : Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*weightNumerator J H t) (S*D) := by
    ipra_rcases lt_or_le t H as hlt | hge with *
    · exact (actual_left_low_bin_weight p k y h J H R N a b A j top hy hh hA hN ha hb hj
        side hlt hsmall hH hscale hp clock).andE₂
    · exact (actual_left_high_bin_weight p k y h J H R N a b A j top hy hh hA hN ha hb hj
        side (.andI (le_trans hHpos hge) hge) hsmall hscale hp).andE₂
  have read : Γ ⊢[PRAAx] assignedBinWeight J H R F U j ≐ weightNumerator J H t := by
    cases top
    · exact sel_one select
    · exact sel_zero select
  exact bound_congr (.eqRefl _) (congrMul (.eqRefl C) read.eqSymm) (.eqRefl _) bound

private theorem signed_weight_at (p k y h J H R N a b A j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) (S*D) := by
  intro Q F S L U C D
  ipra_rcases lt_or_le j U as below | above with *
  · exact side_weight_at p k y h J H R N a b A j false hy hh hA hN ha hb hj
      (le_of_lt below) ((lt_bit_one_iff _ _).iffMpr below) hsmall hH hHpos hscale hp clock
  · have zeroBit : le U j :: Γ ⊢[PRAAx] ltBit j U ≐ zero :=
      .orE (lt_bit_cases j U) .hyp0 (.botE _ (le_lt_absurd _ above.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0)))
    exact side_weight_at p k y h J H R N a b A j true hy hh hA hN ha hb hj
      above zeroBit hsmall hH hHpos hscale hp clock

/-- Every literal stored weight has the assigned signed bin weight and
the same computed three-eighths amplitude and mesh denominator. -/
theorem actual_left_signed_weight_bounds (p k y h J H R N a b A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] signedWeightBounds J H R F U T C (S*D) := by
  intro Q F S L U C D T
  unfold signedWeightBounds
  ipra_enter [live] with [hy, hh, hA, hN, ha, hb, hsmall, hH, hHpos, hscale, hp, clock] using
    [Q, F, S, L, U, C, D, T, subst_heightNumerator, subst_reportHeightDivisions, subst_meshDenominator,
     subst_leftNumerator, subst_weightRows, ceilingNumerator, subst_rootWeight, subst_unit,
     subst_weightDenominator, pw, subst_ap2, PTm.subst_mul, PTm.subst_add, PTm.subst_num,
     two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact signed_weight_at _ _ _ _ _ _ _ _ _ _ _ (var 0)
    hy hh hA hN ha hb live hsmall hH hHpos hscale hp clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftSignedKernelWeight
