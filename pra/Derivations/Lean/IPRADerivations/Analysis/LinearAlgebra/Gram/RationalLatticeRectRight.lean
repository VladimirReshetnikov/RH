import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectProduct

/-! # Right multiplication and products of packed rectangular residues -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (matMul_sub_left)
open RationalLocalInversion (scaleMat_mul_right)

theorem rectKey_mul_right (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iz : Γ ⊢[PRAAx] integerRect Z t a)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (matMul X Z q t a) q a M ≐ rectKey (matMul Y Z q t a) q a M := by
  have d := rectKey_quotient hm ix iy e
  exact rectKey_same hm (integer_mul ix iz) (integer_mul iy iz) (integer_mul d.andE₁ iz)
    (matEq_trans (matEq_symm (matMul_sub_left X Y Z q t a))
      (matEq_trans (matMul_congr_left Z q t a d.andE₂) (scaleMat_mul_right _ _ Z q t a)))

theorem rectKey_product (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iu : Γ ⊢[PRAAx] integerRect U t a) (iv : Γ ⊢[PRAAx] integerRect V t a)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M)
    (f : Γ ⊢[PRAAx] rectKey U t a M ≐ rectKey V t a M) :
    Γ ⊢[PRAAx] rectKey (matMul X U q t a) q a M ≐ rectKey (matMul Y V q t a) q a M :=
  (rectKey_mul_right hm ix iy iu e).eqTrans (rectKey_mul_left hm iy iu iv f)

#print axioms rectKey_product

end LeanProofs.IPRA.Analysis.RationalLatticeBox
