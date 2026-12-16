import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDifference

/-! # A bound for the difference of two vectors in a quadratic ball

The parallelogram identity needs no equality of lengths. Dropping
the nonnegative squared length of the sum leaves twice the sum of
the two original squared lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalPositiveDefiniteInverse (quadForm quadForm_nonneg rationalLE_add_nonneg
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left)
open RationalArgmin (rationalEq rationalLE reflexive transitive)
open RationalArithmetic (add)
open RationalAlgebra (negative_involution add_congr)
open RationalBlockTriangular (matAdd matNeg)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_recode rationalEq_add_congr rationalEq_negative_congr add_zero_left)
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_congr)
open private sum_at neg_left neg_right from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDifference
open private paired from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalParallelogram

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_parallelogram (G X Y m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (quadForm G (matAdd X Y m one) m) (quadForm G (matSub X Y m one) m))
      (add (add (quadForm G X m) (quadForm G X m)) (add (quadForm G Y m) (quadForm G Y m))) := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  have sq := rationalEq_trans (neg_left G Y (matNeg Y m one) m h h)
    (rationalEq_trans (rationalEq_negative_congr (neg_right G Y Y m h h))
      (rationalEq_trans (rationalEq_of_eq (negative_involution _)) (rationalEq_recode _)))
  have sub := rationalEq_trans (sum_at G X (matNeg Y m one) m h h)
    (rationalEq_add_congr (rationalEq_add_congr (rationalEq_refl _) (neg_right G X Y m h h))
      (rationalEq_add_congr (neg_left G Y X m h h) sq))
  exact rationalEq_trans (rationalEq_add_congr (sum_at G X Y m h h) sub) (paired _ _ _ _)

theorem difference_cap {G X Y m T : PTm n} (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m)
    (hx : Γ ⊢[PRAAx] rationalLE (quadForm G X m) (natCode T))
    (hy : Γ ⊢[PRAAx] rationalLE (quadForm G Y m) (natCode T)) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matSub X Y m one) m) (natCode (num 4*T)) := by
  have drop := rationalLE_of_rationalEq_left
    (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _))
    (rationalLE_add_nonneg (quadForm_nonneg G (matAdd X Y m one) m sg pg)
      (reflexive (quadForm G (matSub X Y m one) m)))
  have cap := rationalLE_add_nonneg (rationalLE_add_nonneg hx hx) (rationalLE_add_nonneg hy hy)
  refine transitive drop (rationalLE_of_rationalEq (rationalEq_symm (quadratic_parallelogram G X Y m))
    (rationalEq_of_eq ?_) cap)
  exact (add_congr (natCode_add T T) (natCode_add T T)).eqTrans
    ((natCode_add _ _).eqTrans (natCode_congr (by ipra_ring)))

#print axioms difference_cap

end LeanProofs.IPRA.Analysis.RationalLatticeBox
