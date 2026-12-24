import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection

/-! # Conjugation of rational cyclic vectors

Conjugation dilates by minus one and normalizes each coefficient.
It inverts every cyclic basis element. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (reflect_multiply)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors (modSub modSub_lt rem_add_modSub)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open CyclicRing (reduce subst_reduce reduce_at reduce_twice)
open RationalArithmetic (recode)
open RationalDivision (rationalEq_of_eq recode_eq_of_rationalEq)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalSignedInteger (natCode natCode_congr)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i j : PTm n}

theorem cyclic_conjugate_index (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] modSub d zero i ≐ rem (monus d one * i) d := by
  have hp := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  exact (rem_of_eq (M := d) ((zero_add _).eqTrans
    (congrMonus (.eqRefl d) (Division.div_mod_of_lt hp hi).andE₂))).eqTrans
      (reflect_multiply d i hp (le_of_lt hi)).eqSymm

theorem cyclic_conjugate_dilate (d X : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d X ≐ reduce d (dilate d (monus d one) X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind c hc shifting [d,X] using [subst_cyclicConjugate,subst_reduce,subst_dilate]
  have e := (entry_congr (.eqRefl X') (cyclic_conjugate_index hc)).eqTrans
    (dilate_at (monus d' one) X' hc).eqSymm
  exact ipra_chain [cyclic_conjugate_at d' X' c hc, recode_eq_of_rationalEq (rationalEq_of_eq e),
    ← reduce_at _ hc]

theorem reduce_cyclic_conjugate (d X : PTm n) :
    Γ ⊢[PRAAx] reduce d (cyclicConjugate d X) ≐ cyclicConjugate d X := by
  have h := cyclic_conjugate_dilate (Γ := Γ) d X
  refine Prf.eqTrans ?_ ((reduce_twice d _).eqTrans h.eqSymm)
  ipra_congr_app reduce [.eqRefl d,h] using [subst_reduce]

theorem cyclic_conjugate_involutive (d X : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (cyclicConjugate d X) ≐ reduce d X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind c hc shifting [d,X] using [subst_cyclicConjugate,subst_reduce]
  exact (cyclic_conjugate_involutive_at d' X' c hc).eqTrans (reduce_at X' hc).eqSymm

private theorem recode_nat {x a : PTm n} (h : Γ ⊢[PRAAx] x ≐ natCode a) :
    Γ ⊢[PRAAx] recode x ≐ natCode a :=
  (recode_eq_of_rationalEq (rationalEq_of_eq h)).eqTrans
    (normalize_fixed_point (natCode a) (normalize_well_formed _ _ (le_refl one)))

theorem cyclic_conjugate_basis_at (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (cyclicConjugate d (rationalBasis d i)) j ≐
      natCode (eqb (rem (i+j) d) zero) := by
  have h1 := le_trans (Common.one_le_succ i) hi
  have hp := Common.pos_of_one_le h1
  have hs := modSub_lt hp zero j
  have hz := (rem_add_modSub hp zero j).eqTrans (Division.div_mod_of_lt hp h1).andE₂
  have test := (rotation_delta d j i _ hi hs).eqSymm.eqTrans
    (Common.congrEqb (rem_of_eq (add_comm j i)) hz)
  exact (cyclic_conjugate_at d _ j hj).eqTrans
    (recode_nat ((rational_basis_at d i _ hs).eqTrans (natCode_congr test)))

theorem cyclic_conjugate_one (d : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate d (rationalBasis d zero) ≐ rationalBasis d zero := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind c hc shifting [d] using [subst_cyclicConjugate,subst_rationalBasis]
  have h1 := le_trans (Common.one_le_succ c) hc
  have ix := (rem_of_eq (zero_add c)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le h1) hc).andE₂
  exact ipra_chain [cyclic_conjugate_basis_at (i := zero) h1 hc,
    natCode_congr (Common.congrEqb ix (.eqRefl zero)), ← rational_basis_at d' zero c hc]

theorem cyclic_mul_conjugate_basis (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor d) d (rationalBasis d i)
      (cyclicConjugate d (rationalBasis d i)) ≐ rationalBasis d zero := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind c hc with [hi] shifting [d,i] using [subst_rationalProduct,subst_cyclicTensor,
    subst_cyclicConjugate,subst_rationalBasis]
  have hp := Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  have hj := modSub_lt hp c i'
  have ix := (rem_add_modSub hp c i').eqTrans (Division.div_mod_of_lt hp hc).andE₂
  exact ipra_chain [entry_congr (.eqRefl _) ix.eqSymm,
    cyclic_basis_rotation d' i' _ _ hi hj, recode_nat (cyclic_conjugate_basis_at hi hj),
    natCode_congr (Common.congrEqb ix (.eqRefl zero)), ← rational_basis_at d' zero c hc]

#print axioms cyclic_conjugate_index
#print axioms cyclic_conjugate_dilate
#print axioms reduce_cyclic_conjugate
#print axioms cyclic_conjugate_involutive
#print axioms cyclic_conjugate_basis_at
#print axioms cyclic_conjugate_one
#print axioms cyclic_mul_conjugate_basis

end LeanProofs.IPRA.Algebra.FiniteAlgebra
