import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute

/-! Sum coordinatewise additions of residue vectors over the same finite interval. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at sum_congr)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_add_empty (q F : PTm n) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (digitRows q F zero) ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,F]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ z.eqSymm)
  exact (congrAp2 remF ((congrAdd z z).eqTrans (zero_add _)) (.eqRefl _)).eqTrans (rem_zero _)

private theorem interchange (q F A B C D : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (sumVector q F A B) (sumVector q F C D) ≐
      sumVector q F (sumVector q F A C) (sumVector q F B D) := by
  refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (add_assoc_vec _ _ _ _ _ hq).eqSymm)
  refine sum_congr _ _ (.eqRefl _) ?_
  exact (add_assoc_vec q F B C D hq).eqSymm.eqTrans
    ((sum_congr _ _ (add_comm_vec _ _ _ _) (.eqRefl _)).eqTrans (add_assoc_vec _ _ _ _ _ hq))

theorem fold_add (f g u : PTm 2) (q F N x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 u (var 0) (Syn.shift z) ≐
      sumVector (Syn.shift q) (Syn.shift F) (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] residueVectorSumFold u q F N z ≐
      sumVector q F (residueVectorSumFold f q F N x) (residueVectorSumFold g q F N y) := by
  ipra_induct_upto N using [subst_sumVector,subst_residueVectorSumFold]
  · ipra_rw [residue_vector_sum_fold_zero u,residue_vector_sum_fold_zero f,
      residue_vector_sum_fold_zero g] using [subst_sumVector]
    exact (empty_add_empty _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_sumVector,subst_residueVectorSumFold]
    ipra_rw [residue_vector_sum_fold_succ u,residue_vector_sum_fold_succ f,
      residue_vector_sum_fold_succ g] using [subst_sumVector]
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (interchange _ _ _ _ _ _ hq)

#print axioms empty_add_empty
#print axioms fold_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
