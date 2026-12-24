import IPRADerivations.Algebra.FiniteAlgebra.CyclicQuotient

/-! # A commutative ring of rational cyclic vectors

All laws hold at a variable dimension. The ring can be used for
polynomial calculations, then `of_eq` or `of_exact` returns a proof
in the original iPRA context. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra

variable {n : ℕ} (Γ : List (Fm PTm n)) (d : PTm n)

private theorem distrib (X Y Z : PTm n) :
    Γ ⊢[PRAAx] times d (rationalAdd d X Y) Z ≐ rationalAdd d (times d X Z) (times d Y Z) := by
  unfold times
  refine (cyclic_product_comm _ _ _).eqTrans ((rational_product_add_right _ _ _ _ _).eqTrans ?_)
  ipra_congr_app rationalAdd [.eqRefl d,cyclic_product_comm d Z X,cyclic_product_comm d Z Y]
    using [subst_rationalAdd]

instance commRing : CommRing (Carrier Γ d) where
  add_assoc a b c := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    induction c using vector_ind Γ d
    exact of_congr Γ d (rational_add_assoc _ _ _ _)
  add_comm a b := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    exact of_congr Γ d (rational_add_comm _ _ _)
  zero_add a := by
    induction a using vector_ind Γ d
    exact (of_congr Γ d ((rational_add_comm _ _ _).eqTrans (add_zero _ _))).trans (of_reduce Γ d _)
  add_zero a := by
    induction a using vector_ind Γ d
    exact (of_congr Γ d (add_zero _ _)).trans (of_reduce Γ d _)
  neg_add_cancel a := by
    induction a using vector_ind Γ d
    exact of_congr Γ d (rational_neg_add _ _)
  mul_assoc a b c := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    induction c using vector_ind Γ d
    exact of_congr Γ d (cyclic_product_assoc _ _ _ _)
  mul_comm a b := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    exact of_congr Γ d (cyclic_product_comm _ _ _)
  one_mul a := by
    induction a using vector_ind Γ d
    exact of_reduce Γ d _
  mul_one a := by
    induction a using vector_ind Γ d
    exact (of_congr Γ d (cyclic_product_comm _ _ _)).trans (of_reduce Γ d _)
  zero_mul a := by
    induction a using vector_ind Γ d
    exact of_congr Γ d ((cyclic_product_comm _ _ _).eqTrans (rational_product_zero_right _ _ _))
  mul_zero a := by
    induction a using vector_ind Γ d
    exact of_congr Γ d (rational_product_zero_right _ _ _)
  left_distrib a b c := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    induction c using vector_ind Γ d
    exact of_congr Γ d (rational_product_add_right _ _ _ _ _)
  right_distrib a b c := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    induction c using vector_ind Γ d
    exact of_congr Γ d (distrib Γ d _ _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

theorem of_product (X Y : PTm n) :
    ofVector Γ d (rationalProduct (cyclicTensor d) d X Y) =
      ofVector Γ d X * ofVector Γ d Y := rfl

/-- A ring identity between products recovers the actual packed codes. -/
theorem product_eq {X Y Z W : PTm n}
    (h : ofVector Γ d X * ofVector Γ d Y = ofVector Γ d Z * ofVector Γ d W) :
    Γ ⊢[PRAAx] times d X Y ≐ times d Z W :=
  of_exact Γ d (reduce_product _ _ _ _) (reduce_product _ _ _ _) h

#print axioms commRing
#print axioms of_product
#print axioms product_eq

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
