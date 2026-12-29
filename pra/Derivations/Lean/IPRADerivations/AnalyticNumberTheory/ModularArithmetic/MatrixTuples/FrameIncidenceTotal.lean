import IPRADerivations.Core.Chain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineIncidence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRowIncidence
import IPRADerivations.Core.Fubini

/-! # Total incidence with a coordinate line

Choose a form taking value one at the coordinate vector and then
a vector on which that form takes value one. Both choices have
p^(t−1) possibilities, also over a composite modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (classBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t i Z : PTm n}

def incidencePair : PTm 3 := inst2 lineIncidenceTerm (var 1) (pairT (var 0) (var 2))
def incidenceData (p t i : PTm n) := pairT (pw p t) (lineIncidenceArgs p t i)

ipra_subst incidenceData [subst_pairT,subst_lineIncidenceArgs]

theorem incidencePair_at (Z U x : PTm n) :
    Γ ⊢[PRAAx] inst3 incidencePair Z U x ≐ inst2 lineIncidenceTerm U (pairT Z x) := by
  ipra_eval [incidencePair,subst_inst2]
  apply Prf.eqSymm
  ipra_eval [lineIncidenceTerm,subst_mul,subst_basisColumn,subst_unit]

theorem incidence_at (i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t)) :
    Γ ⊢[PRAAx] inst2 (oB incidencePair) Z (incidenceData p t i) ≐ lineIncidence p t i Z := by
  have b : Γ ⊢[PRAAx] lt Z (size p t one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hz
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (lineIncidence_sum i hp b).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hU] using [subst_pairT,subst_lineIncidenceArgs]
  exact (Fubini.row_pt _ _ _ _).eqTrans (incidencePair_at _ _ _)

theorem incidence_per_form (U : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] inst2 (pB incidencePair) U (incidenceData p t i) ≐
      pw p (pred t) * eqb (mul p one t one U (basisColumn p t i one)) (unit p one) := by
  let b := eqb (mul p one t one U (basisColumn p t i one)) (unit p one)
  have a : Γ ⊢[PRAAx] inst2 (pB incidencePair) U (incidenceData p t i) ≐
      b * ap2 (sumF rowIncidence) (pw p t) (rowIncidenceData p t U) := by
    refine (pB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
    unfold b
    ipra_enter [hz] using [subst_pairT,subst_lineIncidenceArgs,subst_rowIncidenceData,
      subst_eqb,subst_mul,subst_basisColumn,subst_unit]
    exact ipra_chain [Fubini.col_pt _ _ _ _, incidencePair_at _ _ _, lineIncidenceTerm_at _ _ _ _ _,
      congrMul (.eqRefl _) (rowIncidence_at _ _ _ _).eqSymm]
  refine a.eqTrans (Prf.eqTrans ?_ (IPRA.mul_comm _ _))
  ipra_cases eq_or_ne (mul p one t one U (basisColumn p t i one)) (unit p one) as [h,h] with [hp,hi]
  · exact congrMul (.eqRefl _) (row_incidence_sum_of_mul hp hi h)
  · exact (mul_eq_zero_of_left (eqb_of_ne h)).eqTrans (mul_eq_zero_of_left (eqb_of_ne h)).eqSymm

theorem line_incidence_total (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] ap2 (sumF (oB incidencePair)) (pw p t) (incidenceData p t i) ≐
      pw p (pred t) * pw p (pred t) := by
  have a := basisColumn_value_count hp hi (unit_one_lt (le_trans Common.one_le_two hp))
  have b := (frameFiberCount_sum p one t one (basisColumn p t i one) (unit p one)).eqSymm.eqTrans a
  have u := (congrAp2 _ (row_size p t) (.eqRefl _)).eqSymm.eqTrans b
  refine (fubini incidencePair (pw p t) (pw p t) (lineIncidenceArgs p t i)).eqTrans
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) u))
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [hU] with [hp,hi] using [subst_pairT,subst_lineIncidenceArgs,subst_dims,subst_basisColumn,subst_unit]
  exact (incidence_per_form _ hp hi).eqTrans (congrMul (.eqRefl _) (frameFiberBit_at _ _ _ _ _ _ _).eqSymm)

#print axioms incidencePair_at
#print axioms incidence_at
#print axioms incidence_per_form
#print axioms line_incidence_total

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
