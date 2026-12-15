import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Algebra.FiniteAlgebra.ResidueSums
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics

/-! # Modular addition, normalization and summation of residue vectors -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr sum_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_zero_coordinates
  weighted_vector_succ scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (product_vector_zero packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_assoc_vec (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (sumVector q F A B) C ≐ sumVector q F A (sumVector q F B C) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,A,B,C]
  have pos := Common.pos_of_one_le hq
  have ab := rem_eq_of_eq_rem pos (sum_vector_at q' F' A' B' l hl)
  have bc := rem_eq_of_eq_rem pos (sum_vector_at q' F' B' C' l hl)
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact (rem_add_congr pos ab (.eqRefl _)).eqTrans
    ((congrAp2 remF (add_assoc _ _ _) (.eqRefl _)).eqTrans (rem_add_congr pos (.eqRefl _) bc.eqSymm))

theorem add_comm_vec (q F A B : PTm n) :
    Γ ⊢[PRAAx] sumVector q F A B ≐ sumVector q F B A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector]
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF (add_comm _ _) (.eqRefl _)

theorem zero_scalar (q F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (scalarVector q F c A) ≐
      scalarVector q F c A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_digitRows,subst_scalarVector]
  ipra_scope l sh Δ shifting [q,F,c,A]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  have e := scalar_vector_at q' F' c' A' l hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [z,zero_add]
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqTrans e.eqSymm

theorem raw_empty_left (q T F A : PTm n) :
    Γ ⊢[PRAAx] productVector q T F (digitRows q F zero) A ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_productVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,T,F,A]
  have z := packed_zero_coordinates (Γ := Δ) q' F'
  have left := product_vector_zero q' T' F' (digitRows q' F' zero) A' (.orI₁ z)
  exact (zero_coordinates_at _ _ _ left hl).eqTrans (zero_coordinates_at _ _ _ z hl).eqSymm

theorem zero_add_raw_product (q T F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (productVector q T F A B) ≐
      productVector q T F A B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_digitRows,subst_productVector]
  ipra_scope l sh Δ shifting [q,T,F,A,B]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  have e := product_vector_at q' T' F' A' B' l hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [z,zero_add]
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqTrans e.eqSymm

theorem one_vec (q F A : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F one A ≐ sumVector q F (digitRows q F zero) A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_scalarVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF ((one_mul _).eqTrans ((congrAdd z (.eqRefl _)).eqTrans (zero_add _)).eqSymm)
    (.eqRefl _)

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
#print axioms weighted_fold
#print axioms raw_empty_left
#print axioms zero_add_raw_product
#print axioms add_assoc_vec
#print axioms add_comm_vec
#print axioms zero_scalar

end LeanProofs.IPRA.Algebra.FiniteAlgebra
