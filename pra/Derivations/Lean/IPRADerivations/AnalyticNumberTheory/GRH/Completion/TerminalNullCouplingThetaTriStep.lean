import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReverse

/-! Increasing the triangular bound extends every old row by one entry
and appends a singleton row. Together these entries give one new diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tri_inner (f : PTm 2) (q F x m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] inst2 (triBody f) i (triData q F x (succ m)) ≐
      sumVector q F (inst2 (triBody f) i (triData q F x m))
        (inst2 (diagonal f) i (triData q F x (succ m))) := by
  refine (tri_at _ _ _ _ _ _).eqTrans ((residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (Prf.eqTrans ?_ (tri_at _ _ _ _ _ _).eqSymm) (diagonal_at _ _ _ _ _ _).eqSymm
  ipra_rw [Common.monus_succ_of_le (Common.le_of_lt_succ hi)] using [subst_residueVectorSumFold]

private theorem tri_boundary (f : PTm 2) (q F x m : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody f) m (triData q F x m) ≐
      sumVector q F (digitRows q F zero) (inst2 (diagonal f) m (triData q F x m)) := by
  refine (tri_at _ _ _ _ _ _).eqTrans ((residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ ?_ (diagonal_at _ _ _ _ _ _).eqSymm
  ipra_rw [monus_self] using [subst_residueVectorSumFold]
  exact residue_vector_sum_fold_zero _ _ _ _

theorem triangle_zero_general (f : PTm 2) (q F x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] triangle f q F x zero ≐
      residueVectorSumFold (diagonal f) q F (succ zero) (triData q F x zero) := by
  refine (residue_vector_sum_fold_succ (triBody f) _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (empty_add_fold _ _ _ _ _ hq))
  refine sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) ?_
  exact (tri_boundary f _ _ _ _).eqTrans
    ((sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _).eqSymm (.eqRefl _)).eqTrans
      (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm)

theorem triangle_succ_general (f : PTm 2) (q F x m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] triangle f q F x (succ m) ≐
      sumVector q F (triangle f q F x m)
        (residueVectorSumFold (diagonal f) q F (succ (succ m)) (triData q F x (succ m))) := by
  let y := triData q F x (succ m)
  have inside : Γ ⊢[PRAAx] residueVectorSumFold (triBody f) q F (succ m) y ≐
      sumVector q F (triangle f q F x m) (residueVectorSumFold (diagonal f) q F (succ m) y) := by
    unfold y triangle
    refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] using [subst_triData]
    exact tri_inner _ _ _ _ _ _ hi
  refine (residue_vector_sum_fold_succ (triBody f) q F (succ m) y).eqTrans ?_
  refine (sum_congr _ _ inside (tri_boundary f q F x (succ m))).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans (Prf.eqTrans ?_
    (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm)
  exact sum_congr _ _ ((add_comm_vec _ _ _ _).eqTrans (empty_add_fold _ _ _ _ _ hq)) (.eqRefl _)

#print axioms triangle_zero_general
#print axioms triangle_succ_general

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
