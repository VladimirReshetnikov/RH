import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Core.Chain

/-! # Composing rational matrix equations with scalar factors

To compose `a A = b B` with `c B = d D`, multiply the first equation by
`c` and the second by `b`. This works even when a factor vanishes.
The matrix arguments can be products with different parenthesizations.
Use `ipra_mat_mul` or `ipra_mat_expr` on the unscaled equalities.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScaledMatrixEq

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalLocalInversion
  (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_comm)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_congr_left matMul_congr_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A B M N : PTm n}

theorem scaledMatEq_mul_left (L K : PTm n)
    (h : Γ ⊢[PRAAx] matEq (scaleMat a A M N) (scaleMat b B M N) M N) :
    Γ ⊢[PRAAx] matEq (scaleMat a (matMul L A K M N) K N) (scaleMat b (matMul L B K M N) K N) K N :=
  ipra_chain matEq_trans [matEq_symm (scaleMat_mul_left a L A K M N),
    matMul_congr_right L K M N h, scaleMat_mul_left b L B K M N]

theorem scaledMatEq_mul_right (R K : PTm n)
    (h : Γ ⊢[PRAAx] matEq (scaleMat a A M N) (scaleMat b B M N) M N) :
    Γ ⊢[PRAAx] matEq (scaleMat a (matMul A R M N K) M K) (scaleMat b (matMul B R M N K) M K) M K :=
  ipra_chain matEq_trans [matEq_symm (scaleMat_mul_right a A R M N K),
    matMul_congr_left R M N K h, scaleMat_mul_right b B R M N K]

theorem scaledMatEq_transpose
    (h : Γ ⊢[PRAAx] matEq (scaleMat a A M N) (scaleMat b B M N) M N) :
    Γ ⊢[PRAAx] matEq (scaleMat a (transpose A M N) N M) (scaleMat b (transpose B M N) N M) N M :=
  ipra_chain matEq_trans [matEq_symm (transpose_scaleMat a A M N),
    transpose_congr_matEq h, transpose_scaleMat b B M N]

theorem scaledMatEq_congr {X Y : PTm n}
    (h : Γ ⊢[PRAAx] matEq (scaleMat a A M N) (scaleMat b B M N) M N)
    (left : Γ ⊢[PRAAx] matEq X A M N) (right : Γ ⊢[PRAAx] matEq B Y M N) :
    Γ ⊢[PRAAx] matEq (scaleMat a X M N) (scaleMat b Y M N) M N :=
  ipra_chain matEq_trans [scaleMat_congr_matEq (rationalEq_refl a) left, h,
    scaleMat_congr_matEq (rationalEq_refl b) right]

/-- Compose two scaled equations through `B = C`, accumulating scalar factors in order.
The outer equalities allow the caller to state the answer in its own coordinates. -/
theorem scaledMatEq_compose {c d s t C D X Y : PTm n}
    (h : Γ ⊢[PRAAx] matEq (scaleMat a A M N) (scaleMat b B M N) M N)
    (k : Γ ⊢[PRAAx] matEq (scaleMat c C M N) (scaleMat d D M N) M N)
    (hs : Γ ⊢[PRAAx] rationalEq s (multiply a c)) (ht : Γ ⊢[PRAAx] rationalEq (multiply b d) t)
    (left : Γ ⊢[PRAAx] matEq X A M N) (mid : Γ ⊢[PRAAx] matEq B C M N)
    (right : Γ ⊢[PRAAx] matEq D Y M N) :
    Γ ⊢[PRAAx] matEq (scaleMat s X M N) (scaleMat t Y M N) M N :=
  ipra_chain matEq_trans [
    scaleMat_congr_matEq (rationalEq_trans hs (rationalEq_of_eq (multiply_commutative a c))) left,
    matEq_symm (scaleMat_scaleMat c a A M N),
    scaleMat_congr_matEq (rationalEq_refl c) h, scaleMat_comm c b B M N,
    scaleMat_congr_matEq (rationalEq_refl b) (scaleMat_congr_matEq (rationalEq_refl c) mid),
    scaleMat_congr_matEq (rationalEq_refl b) k, scaleMat_scaleMat b d D M N,
    scaleMat_congr_matEq ht right]

end LeanProofs.IPRA.Analysis.RationalScaledMatrixEq
