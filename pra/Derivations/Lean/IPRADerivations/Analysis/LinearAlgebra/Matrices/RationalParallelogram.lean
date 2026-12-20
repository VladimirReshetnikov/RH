import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Parallelogram identity and a squared length bound for differences -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalMatrixAlgebra
open RationalBlockTriangular (matNeg matAdd matNeg_at)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixTraceAndProjectors (matSub transpose_matNeg)
open RationalPositiveDefiniteInverse (bilinearForm quadForm quadForm_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalOrthogonalBasis (rationalLE_of_rationalEq)
open RationalArgmin (rationalEq rationalLE reflexive transitive)
open RationalArithmetic (add negative)
open RationalAlgebra (add_shuffle negative_involution)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_add_congr
  rationalEq_negative_congr rationalEq_recode subtract_self add_zero_left add_zero_right)
open RationalPositiveDefiniteEquivalence (quadForm_add_expand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_negative (G u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm G (matNeg u m one) v m) (negative (bilinearForm G u v m)) := by
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  have left := matEq_trans (matMul_congr_left G one m m (transpose_matNeg (Γ := Γ) u m one))
    (matMul_neg_left _ _ _ _ _)
  have eq := matEq_trans (matMul_congr_left v one m one left) (matMul_neg_left _ _ _ _ _)
  exact rationalEq_trans (matEq_at eq pos pos) (rationalEq_of_eq (matNeg_at _ _ _ _ _ pos pos))

theorem right_negative (G u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm G u (matNeg v m one) m) (negative (bilinearForm G u v m)) := by
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (matEq_at (matMul_neg_right _ _ _ _ _) pos pos)
    (rationalEq_of_eq (matNeg_at _ _ _ _ _ pos pos))

theorem negative_length (G v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matNeg v m one) m) (quadForm G v m) :=
  rationalEq_trans (left_negative G v _ m)
    (rationalEq_trans (rationalEq_negative_congr (right_negative G v v m))
    (rationalEq_trans (rationalEq_of_eq (negative_involution _)) (rationalEq_recode _)))

private theorem paired (a b c d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (add (add a b) (add c d))
      (add (add a (negative b)) (add (negative c) d))) (add (add a a) (add d d)) := by
  refine rationalEq_trans (rationalEq_of_eq (add_shuffle _ _ _ _)) (rationalEq_add_congr ?_ ?_)
  · refine rationalEq_trans (rationalEq_of_eq (add_shuffle _ _ _ _)) ?_
    refine rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) (rationalEq_of_eq (subtract_self b))) ?_
    exact rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)
  · refine rationalEq_trans (rationalEq_of_eq (add_shuffle _ _ _ _)) ?_
    refine rationalEq_trans (rationalEq_add_congr (rationalEq_of_eq (subtract_self c)) (rationalEq_refl _)) ?_
    exact rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _)

theorem parallelogram (G u v m : PTm n) :
    let a := quadForm G u m
    let b := quadForm G v m
    Γ ⊢[PRAAx] rationalEq
      (add (quadForm G (matAdd u v m one) m) (quadForm G (matSub u v m one) m))
      (add (add a a) (add b b)) := by
  intro a b
  refine rationalEq_trans (rationalEq_add_congr (quadForm_add_expand G u v m) ?_) (paired _ _ _ _)
  exact rationalEq_trans (quadForm_add_expand G u (matNeg v m one) m)
    (rationalEq_add_congr (rationalEq_add_congr (rationalEq_refl _) (right_negative G u v m))
      (rationalEq_add_congr (left_negative G v u m) (negative_length G v m)))

theorem difference_length (G u v m a b : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hu : Γ ⊢[PRAAx] rationalLE (quadForm G u m) a)
    (hv : Γ ⊢[PRAAx] rationalLE (quadForm G v m) b) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matSub u v m one) m) (add (add a a) (add b b)) := by
  have pos := quadForm_nonneg G (matAdd u v m one) m sym piv
  have le := add_monotone _ _ _ _ pos (reflexive (quadForm G (matSub u v m one) m))
  have low := rationalEq_trans (Γ := Γ) (rationalEq_of_eq (add_zero_left (quadForm G (matSub u v m one) m)))
    (rationalEq_recode _)
  exact transitive (rationalLE_of_rationalEq low (parallelogram G u v m) le)
    (add_monotone _ _ _ _ (add_monotone _ _ _ _ hu hu) (add_monotone _ _ _ _ hv hv))

#print axioms parallelogram
#print axioms difference_length

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
