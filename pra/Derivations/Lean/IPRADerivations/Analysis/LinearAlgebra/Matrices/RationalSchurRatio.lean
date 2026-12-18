import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # Monotonicity of the determinant ratio of a principal block

For positive definite matrices ordered by their quadratic forms, the
determinant of the whole matrix divided by that of an initial principal
block is monotone. Cross multiplication keeps the empty cases uniform. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalSchurRatio

open_ipra
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalBlockMatrices (subMat)
open RationalBlockSchur (blockSchur determinant_blockSchur)
open RationalDivision (positive_nonzero rationalEq_multiply_congr rationalEq_refl rationalEq_symm rationalEq_of_eq)
open RationalLoewnerAndFischer
open RationalOrthogonalBasis (positivePivots_bordered_mpr)
open RationalPositiveDefiniteEquivalence (loewnerLe symmetric_principal_subMat)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem swap_outer (x y z : PTm n) :
    Γ ⊢[PRAAx] multiply x (multiply y z) ≐ multiply y (multiply x z) :=
  (multiply_associative x y z).eqSymm.eqTrans ((multiply_congr (multiply_commutative x y)
    (.eqRefl z)).eqTrans (multiply_associative y x z))

theorem leading_block {A B p q : PTm n} (sa : Γ ⊢[PRAAx] symmetric A (p+q))
    (sb : Γ ⊢[PRAAx] symmetric B (p+q)) (pa : Γ ⊢[PRAAx] positivePivots A (p+q))
    (h : Γ ⊢[PRAAx] loewnerLe A B (p+q)) :
    let a := determinant (subMat A zero zero p p) p
    let b := determinant (subMat B zero zero p p) p
    Γ ⊢[PRAAx] rationalLE (multiply b (determinant A (p+q))) (multiply a (determinant B (p+q))) := by
  intro a b
  have pb := positivePivots_of_loewnerLe _ _ _ sa sb pa h
  have lim := le_congr (Γ := Γ) (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)
  have first := positivePivots_bordered_mpr A p q sa pa
  have ca := positive_determinant_of_positivePivots _ _ (symmetric_principal_subMat lim sa) first.andE₁
  have cb := positive_determinant_of_positivePivots _ _ (symmetric_principal_subMat lim sb)
    (positivePivots_bordered_mpr B p q sb pb).andE₁
  have na := positive_nonzero ca
  have nb := positive_nonzero cb
  have bound := loewnerLe_determinant_le _ _ _ (symmetric_blockSchur A p q sa na)
    (symmetric_blockSchur B p q sb nb) first.andE₂ (loewnerLe_blockSchur A B p q sa sb first.andE₁ h)
  have price := rationalLE_mul_pos_left ca (rationalLE_mul_pos_left cb bound)
  have exchange := rationalEq_of_eq (Γ := Γ) (swap_outer a b (determinant (blockSchur A p q) q))
  exact rationalLE_of_rationalEq
    (RationalDivision.rationalEq_trans exchange (rationalEq_multiply_congr (rationalEq_refl b)
      (rationalEq_symm (determinant_blockSchur A p q na))))
    (rationalEq_multiply_congr (rationalEq_refl a) (rationalEq_symm (determinant_blockSchur B p q nb)))
    price

#print axioms swap_outer
#print axioms leading_block

end LeanProofs.IPRA.Analysis.RationalSchurRatio
