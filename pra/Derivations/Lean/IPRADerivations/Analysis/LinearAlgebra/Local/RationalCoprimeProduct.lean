import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer

/-! # Multiplying integral columns with prescribed coprime norm factors

The absolute norm is multiplicative, including on singular columns.
If the two quotients avoid every prime up to C, divisors at most C can
be multiplied without introducing a common factor with the new quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good subst_good)
open Products (fact)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralBlocks (integerBasis integerRect integer_mul integer_regular)
open RationalMatrixAlgebra (determinant_congr_matEq determinant_matMul)
open RationalStarAlgebraTraceForm (isRatAlg regRep algMul regRep_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m X Y r s C : PTm n}

def goodClean (E m X r C : PTm n) : Fm PTm n :=
  good r (norm E m X) ⋏ (gcd (quo (norm E m X) r) (fact C) ≐ one)

ipra_subst goodClean {k} [subst_good, ↓Gcd.subst_gcd, subst_norm, quo, fact, subst_ap2]

theorem integer_product (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (iy : Γ ⊢[PRAAx] integerRect Y m one) :
    Γ ⊢[PRAAx] integerRect (algMul E m X Y) m one :=
  integer_mul (integer_regular base ix) iy

theorem norm_product (alg : Γ ⊢[PRAAx] isRatAlg E e m) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (iy : Γ ⊢[PRAAx] integerRect Y m one) :
    Γ ⊢[PRAAx] norm E m X * norm E m Y ≐ norm E m (algMul E m X Y) := by
  have det := determinant_congr_matEq _ _ m (regRep_algMul E e m X Y alg)
  exact magnitude_product (integer_regular base ix) (integer_regular base iy)
    (rationalEq_symm (rationalEq_trans det (determinant_matMul (regRep E m X) (regRep E m Y) m)))
    (absolute_weight (integer_regular base (integer_product base ix iy)))

theorem clean_product (alg : Γ ⊢[PRAAx] isRatAlg E e m) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (iy : Γ ⊢[PRAAx] integerRect Y m one)
    (br : Γ ⊢[PRAAx] le r C) (bs : Γ ⊢[PRAAx] le s C)
    (hx : Γ ⊢[PRAAx] goodClean E m X r C) (hy : Γ ⊢[PRAAx] goodClean E m Y s C) :
    Γ ⊢[PRAAx] goodClean E m (algMul E m X Y) (r*s) C := by
  unfold goodClean
  ipra_rw [← norm_product alg base ix iy] using [subst_good, ↓Gcd.subst_gcd, quo, fact, subst_ap2]
  exact DiophantineNumberTheory.CoprimeFactor.mul hx.andE₁ hy.andE₁ br bs hx.andE₂ hy.andE₂

#print axioms integer_product
#print axioms norm_product
#print axioms clean_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
