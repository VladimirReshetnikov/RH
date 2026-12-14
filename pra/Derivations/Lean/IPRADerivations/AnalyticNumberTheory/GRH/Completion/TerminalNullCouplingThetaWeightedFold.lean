import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct

/-! Compare a coordinatewise sum of vectors with the additive fold.
Multiplication by one reduces each input coordinate, an operation that
fixes every product in the monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr sum_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_zero_coordinates
  weighted_vector_succ scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_vec (q F A : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F one A ≐ sumVector q F (digitRows q F zero) A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_scalarVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF ((one_mul _).eqTrans ((congrAdd z (.eqRefl _)).eqTrans (zero_add _)).eqSymm)
    (.eqRefl _)

theorem one_product (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F one (monicMul q F R S A B) ≐ monicMul q F R S A B :=
  (one_vec _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

theorem weighted_fold (f g : PTm 2) (q F N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      scalarVector (Syn.shift q) (Syn.shift F) one (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] weightedVector one f q F N x ≐ residueVectorSumFold g q F N y := by
  ipra_induct_upto N using [subst_weightedVector,subst_residueVectorSumFold]
  · refine Prf.eqTrans ?_ (residue_vector_sum_fold_zero g q F y).eqSymm
    refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
    ipra_enter [hl] using [subst_weightedVector,subst_digitRows]
    ipra_scope l sh Δ shifting [q,F,x]
    exact (zero_coordinates_at _ _ l (weighted_vector_zero_coordinates one f q' F' x') hl).eqTrans
      (zero_coordinates_at _ _ l (packed_zero_coordinates q' F') hl).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_weightedVector,subst_residueVectorSumFold]
    refine (weighted_vector_succ one f _ _ _ _ hq).eqTrans
      (Prf.eqTrans ?_ (residue_vector_sum_fold_succ g _ _ _ _).eqSymm)
    rw [SumTactics.inst2_one]
    exact sum_congr _ _ ih (h.allOpen.wk2.impE hi)

#print axioms one_vec
#print axioms one_product
#print axioms weighted_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
