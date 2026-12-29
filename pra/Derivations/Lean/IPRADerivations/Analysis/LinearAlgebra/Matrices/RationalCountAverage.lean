import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Core.Chain

/-! # Idempotence of a normalized count matrix

The relation C² = c C suffices to make C/c idempotent.
The scalar argument works for every nonzero rational c. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (reciprocal rationalEq_of_eq rationalEq_refl)
open RationalIndependentColumns (idempotent)
open RationalMatrixScaling (scaleMat scaleMat_at scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq matEq_scaleMat_reciprocal)
open RationalNaturalScaling (nat_nonzero)
open RationalPrimeValuation (nonzero)
open RationalSignedInteger (natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C m i j a c : PTm n}

theorem count_scale_cell (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hc : Γ ⊢[PRAAx] cell C i j ≐ natCode a)
    (he : Γ ⊢[PRAAx] cell A i j ≐ natCode (c * a)) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell (scaleMat (natCode c) C m m) i j) :=
  rationalEq_of_eq (ipra_chain [he, ← natCode_multiply c a,
    ← multiply_congr (.eqRefl (natCode c)) hc, ← scaleMat_at _ _ m m i j hi hj])

theorem idempotent_of_scaled_square (hc : Γ ⊢[PRAAx] nonzero c)
    (sq : Γ ⊢[PRAAx] matEq (matMul C C m m m) (scaleMat c C m m) m m) :
    Γ ⊢[PRAAx] idempotent (scaleMat (reciprocal c) C m m) m := by
  have fix := matEq_trans (scaleMat_mul_left (reciprocal c) C C m m m)
    (matEq_symm (matEq_scaleMat_reciprocal hc (matEq_symm sq)))
  exact matEq_trans (scaleMat_mul_right (reciprocal c) C _ m m m)
    (scaleMat_congr_matEq (rationalEq_refl _) fix)

theorem idempotent_of_count_square (hc : Γ ⊢[PRAAx] le one c)
    (sq : Γ ⊢[PRAAx] matEq (matMul C C m m m) (scaleMat (natCode c) C m m) m m) :
    Γ ⊢[PRAAx] idempotent (scaleMat (reciprocal (natCode c)) C m m) m :=
  idempotent_of_scaled_square (nat_nonzero c hc) sq

#print axioms count_scale_cell
#print axioms idempotent_of_scaled_square
#print axioms idempotent_of_count_square

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
