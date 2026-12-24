import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalZeroNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # A small explicit member of every full ideal

Multiplying the identity by the index gives an element of norm
equal to the d-th power of the index. Its relative size is at
most that power. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_refl)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A : PTm n}

theorem ideal_scalar_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) :
    let X := scaleMat (natCode (weight A d)) e d one
    Γ ⊢[PRAAx] integerRect X d one ⋏ latticeMem A d X ⋏ neg (vecZero X d) ⋏
      le (relativeSize E A d X) (pw (weight A d) d) := by
  intro X
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have ix := integer_scale (weight A d) ie
  have mem := ideal_denominator ord a (dvd_refl _)
  have eq : Γ ⊢[PRAAx] norm E d X ≐ pw (weight A d) d :=
    ipra_chain [norm_scale (c := weight A d) base ie (matEq_refl _ d one),
      congrMul (.eqRefl _) (norm_unit ord.andE₁.andE₁.andE₁ base ie),Common.mul_one_right _]
  refine ipra_and [ix,mem,?_,?_]
  · have pos := le_congr (.eqRefl _) eq.eqSymm (pw_one_le a.andE₂.andE₁ d)
    exact .impI ((Order.ne_symm (Common.ne_of_lt pos.wk)).impE
      (norm_of_zero base.wk ix.wk ord.andE₂.andE₂.andE₂.andE₂.wk Prf.hyp0))
  · exact le_congr (one_mul _) ((ideal_relative_exact ord a ix mem).eqTrans eq)
      (mul_le_mul_right _ a.andE₂.andE₁)

#print axioms ideal_scalar_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
