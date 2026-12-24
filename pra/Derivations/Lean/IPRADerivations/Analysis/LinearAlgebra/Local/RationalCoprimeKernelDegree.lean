import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegreeGcd
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Kernel degree from a quotient of coprime norm

If XY = mG and G is invertible modulo m, the complementary kernels
have degrees with product m^d. Coprimality of the norm of G with m
then determines the degree of the Y-kernel on every full ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left paired_divisors)
open RationalBlockTriangular (matAdd zeroMat)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect integer_zero)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m X Y G P Q : PTm n}

theorem coprime_kernel_pair (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ig : Γ ⊢[PRAAx] integerRect G d one)
    (xy : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode m) G d one) d one)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (iq : Γ ⊢[PRAAx] integerRect Q d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd (algMul E d G P) (scaleMat (natCode m) Q d one)
      d one) e d one) :
    Γ ⊢[PRAAx] kernelPair E e d Y X G m Q (zeroMat d one) (zeroMat d one) P := by
  unfold kernelPair bezoutFour
  refine ipra_and [iy,ix,ig,hm,xy,iq,integer_zero d one,integer_zero d one,ip,?_]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [split]
  linear_combination split

theorem coprime_kernel_degree (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ig : Γ ⊢[PRAAx] integerRect G d one)
    (xy : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode m) G d one) d one)
    (cop : Γ ⊢[PRAAx] gcd m (norm E d G) ≐ one)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (iq : Γ ⊢[PRAAx] integerRect Q d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd (algMul E d G P) (scaleMat (natCode m) Q d one)
      d one) e d one) :
    Γ ⊢[PRAAx] kernelDegree E A d Y m ≐ gcd (pw m d) (norm E d X) := by
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have pair := coprime_kernel_pair ord hm ix iy ig xy ip iq split
  have yx := matEq_trans (algMul_comm c Y X) xy
  exact paired_divisors (paired_degrees ord a pair) (pw_one_le hm d)
    (kernel_divides_norm ord a iy hm ix ig yx)
    (kernel_divides_norm ord (kernel_full ord a iy hm) ix hm iy ig xy)
    ((norm_product c.andE₁ base ix iy).eqTrans (norm_scale base ig xy))
    (coprime_pow_left cop d)

#print axioms coprime_kernel_pair
#print axioms coprime_kernel_degree

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
