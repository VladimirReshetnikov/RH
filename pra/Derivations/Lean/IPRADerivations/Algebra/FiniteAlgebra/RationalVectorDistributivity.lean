import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProjection
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity

/-! # Left multiplication of packed rational vectors

For any multiplication tensor, a fixed left factor preserves addition,
scalar multiplication and zero as equalities of the packed codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_product_add_right (T d X Y Z : PTm n) :
    Γ ⊢[PRAAx] rationalProduct T d X (rationalAdd d Y Z) ≐
      rationalAdd d (rationalProduct T d X Y) (rationalProduct T d X Z) := by
  refine rational_product_eq_add T d X _ _ _ ?_
  ipra_bind i hi shifting [T,d,X,Y,Z] using [subst_rationalAdd,subst_rationalProduct]
  exact ipra_chain [
    rational_coordinate_add_right T' d' X' Y' Z' i,
    ← add_congr (rational_product_at T' d' X' Y' i hi) (rational_product_at T' d' X' Z' i hi)]

theorem rational_product_scale_right (T d X c Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct T d X (rationalScale d c Y) ≐
      rationalScale d c (rationalProduct T d X Y) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [T,d,X,c,Y] using [subst_rationalProduct,subst_rationalScale]
  exact (rational_product_scale_right_at T' d' c' X' Y' i hi).eqTrans
    (rational_scale_at d' c' (rationalProduct T' d' X' Y') i hi).eqSymm

theorem rational_product_zero_right (T d X : PTm n) :
    Γ ⊢[PRAAx] rationalProduct T d X (rationalZero d) ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [T,d,X] using [subst_rationalProduct,subst_rationalZero]
  exact ipra_chain [
    rational_product_at T' d' X' (rationalZero d') i hi,
    rational_coordinate_zero_right T' d' X' i,
    ← rational_zero_at d' i hi]

#print axioms rational_product_add_right
#print axioms rational_product_scale_right
#print axioms rational_product_zero_right

end LeanProofs.IPRA.Algebra.FiniteAlgebra
