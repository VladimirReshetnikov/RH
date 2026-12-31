import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderDet
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderedDetSquare
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortPreimage

/-! # A short image for a rational matrix with small squared determinant

Clear the matrix T by b. The integral competitor for bT has image height
squared at most b² C if det(T)² ≤ C^m. Squaring before taking the m-th
root avoids rounding a square root of C. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative natCode_multiply
  natCode_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalColumnHeight (height)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one scaled_det_square_eq)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (matMul)
open RationalMetricGraph (scaled_nonzero)
open RationalMetricPairing (integer_square_exact)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open RationalOrderLaws (le_of_natCode_le)
open RationalOrthogonalBasis (vecZero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m b C : PTm n}

def shortInput (T m b : PTm n) := competitor (scaleMat (natCode b) T m m) m

ipra_subst shortInput [subst_competitor,subst_scaleMat,subst_natCode]

theorem cleared_weight_square (it : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode b) T m m) m)
    (det : Γ ⊢[PRAAx] rationalLE (multiply (determinant T m) (determinant T m)) (natCode (pw C m))) :
    let A := scaleMat (natCode b) T m m
    Γ ⊢[PRAAx] le (weight A m * weight A m) (pw (b*b*C) m) := by
  intro A
  have h := multiply_monotone _ _ _ (natCode_nonnegative (pw b m * pw b m)) det
  have lhs := (scaled_det_square_eq (Γ := Γ) b T m).eqSymm.eqTrans
    (integer_square_exact (determinant_denominator_one A m it))
  have rhs := (natCode_multiply (Γ := Γ) (pw b m * pw b m) (pw C m)).eqTrans
    (natCode_congr ((congrMul (pw_mul_bases b b m).eqSymm (.eqRefl _)).eqTrans
      (pw_mul_bases (b*b) C m).eqSymm))
  exact le_of_natCode_le (rationalLE_congr lhs rhs h)

theorem short_input (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T m))
    (it : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode b) T m m) m)
    (det : Γ ⊢[PRAAx] rationalLE (multiply (determinant T m) (determinant T m)) (natCode (pw C m))) :
    let v := shortInput T m b
    let Y := matMul (scaleMat (natCode b) T m m) v m m one
    Γ ⊢[PRAAx] integerRect v m one ⋏ neg (vecZero v m) ⋏ le (height Y m * height Y m) (b*b*C) := by
  intro v Y
  ipra_rcases short_image it (scaled_nonzero hb nz) hm as ⟨iv,live,_,low⟩
  refine .andI iv (.andI live (natural_power_order_reflect _ _ _ hm ?_))
  exact le_trans (le_congr (pw_mul_bases _ _ m).eqSymm (.eqRefl _) (Common.mul_le_mul low low))
    (cleared_weight_square it det)

#print axioms subst_shortInput
#print axioms cleared_weight_square
#print axioms short_input

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
