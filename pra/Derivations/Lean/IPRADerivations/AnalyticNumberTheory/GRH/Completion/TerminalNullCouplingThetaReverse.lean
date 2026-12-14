import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefix

/-! Reverse a finite residue sum by transferring one summand from the
end of one prefix to the end of the other. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_add_fold (f : PTm 2) (q F N x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (residueVectorSumFold f q F N x) ≐
      residueVectorSumFold f q F N x := by
  ipra_induct N using [subst_sumVector,subst_digitRows,subst_residueVectorSumFold]
  · ipra_rw [residue_vector_sum_fold_zero] using [subst_sumVector]
    exact empty_add_empty _ _
  · ipra_step [ih] with [hq] using [subst_sumVector,subst_digitRows,subst_residueVectorSumFold]
    ipra_rw [residue_vector_sum_fold_succ] using [subst_sumVector]
    exact (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans (sum_congr _ _ ih (.eqRefl _))

private theorem reverse_prefix (f g : PTm 2) (q F m x y t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (monus (Syn.shift m) (var 0)) (Syn.shift y)))
    (ht : Γ ⊢[PRAAx] le t (succ m)) :
    Γ ⊢[PRAAx] sumVector q F (residueVectorSumFold f q F t x)
      (residueVectorSumFold g q F (monus (succ m) t) y) ≐ residueVectorSumFold g q F (succ m) y := by
  ipra_induct_upto t using [subst_sumVector,subst_residueVectorSumFold]
  · ipra_rw [residue_vector_sum_fold_zero,monus_zero] using [subst_sumVector,subst_residueVectorSumFold]
    exact empty_add_fold _ _ _ _ _ hq
  · ipra_step [ih,hi] with [hq,ht] using [subst_sumVector,subst_residueVectorSumFold]
    ipra_scope i sh Δ shifting [q,F,m,x,y]
    have live := lt_of_lt_of_le hi ht
    have tip := h.allOpen.wk2.impE live
    have cut := (Common.monus_succ_of_lt live).eqTrans (congrSucc (succ_monus_succ m' i))
    ipra_rw [cut,residue_vector_sum_fold_succ g] at ih using [subst_sumVector,subst_residueVectorSumFold]
    ipra_rw [residue_vector_sum_fold_succ f,succ_monus_succ] using [subst_sumVector,subst_residueVectorSumFold]
    refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ ih)
    exact sum_congr _ _ (.eqRefl _) ((add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) tip))

theorem fold_reverse (f g : PTm 2) (q F m x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (monus (Syn.shift m) (var 0)) (Syn.shift y))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q F (succ m) x ≐ residueVectorSumFold g q F (succ m) y := by
  have eq := reverse_prefix f g q F m x y (succ m) hq h (le_refl _)
  ipra_rw [monus_self,residue_vector_sum_fold_zero] at eq using [subst_sumVector,subst_residueVectorSumFold]
  exact (empty_add_fold f q F (succ m) x hq).eqSymm.eqTrans ((add_comm_vec _ _ _ _).eqTrans eq)

#print axioms empty_add_fold
#print axioms fold_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
