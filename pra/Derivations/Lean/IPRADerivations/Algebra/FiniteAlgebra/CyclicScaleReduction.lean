import IPRADerivations.Algebra.FiniteAlgebra.CyclicReduction

/-! # Canonical packed vectors after rational scaling -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply_guard)
open LeanProofs.IPRA.Analysis.RationalDivision (recode_eq_of_rationalEq rationalEq_of_eq)
open LeanProofs.IPRA.Analysis.RationalNormalForm (normalize_fixed_point)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reduce_scale (d a X : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalScale d a X) ≐ rationalScale d a X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,a,X] using [subst_reduce,subst_rationalScale]
  have read := rational_scale_at d' a' X' i hi
  exact ipra_chain [reduce_at _ hi, recode_eq_of_rationalEq (rationalEq_of_eq read),
    normalize_fixed_point _ (multiply_guard _ _), ← read]

#print axioms reduce_scale

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
