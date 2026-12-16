import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralVolume

/-! # The factor contributed by a change of columns after division by the level -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockRank (integral_multiple)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_refl rationalEq_multiply_congr)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_right)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B S M m D i Δ : PTm n}

theorem quotient_right (M : PTm n) (eq : Γ ⊢[PRAAx] matEq A (matMul B S m m m) m m) :
    Γ ⊢[PRAAx] matEq (quotient M A m) (matMul (quotient M B m) S m m m) m m :=
  matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) eq) (matEq_symm (scaleMat_mul_right _ B S m m m))

theorem quotient_power
    (eq : Γ ⊢[PRAAx] matEq A (matMul B S m m m) m m)
    (vol : Γ ⊢[PRAAx] rationalEq (determinant S m) (power D i))
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs D) (natCode Δ))
    (ia : Γ ⊢[PRAAx] integerMatrix (quotient M A m) m)
    (ib : Γ ⊢[PRAAx] integerMatrix (quotient M B m) m) :
    Γ ⊢[PRAAx] magnitude (determinant (quotient M A m) m) ≐
      magnitude (determinant (quotient M B m) m)*pw Δ i := by
  have prod := rationalEq_trans (determinant_congr_matEq _ _ _ (quotient_right M eq))
    (rationalEq_trans (determinant_matMul _ _ _) (rationalEq_multiply_congr (rationalEq_refl _) vol))
  exact integral_multiple prod (determinant_denominator_one _ _ ib) (determinant_denominator_one _ _ ia) size

theorem quotient_power_le
    (eq : Γ ⊢[PRAAx] matEq A (matMul B S m m m) m m)
    (vol : Γ ⊢[PRAAx] rationalEq (determinant S m) (power D i))
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs D) (natCode Δ))
    (ia : Γ ⊢[PRAAx] integerMatrix (quotient M A m) m)
    (ib : Γ ⊢[PRAAx] integerMatrix (quotient M B m) m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (quotient M A m) m)) :
    Γ ⊢[PRAAx] le (pw Δ i) (magnitude (determinant (quotient M A m) m)) := by
  have exactValue := quotient_power eq vol size ia ib
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) exactValue nz)
  exact le_congr (one_mul _) exactValue.eqSymm (mul_le_mul_right _ pos)

#print axioms quotient_power
#print axioms quotient_power_le

end LeanProofs.IPRA.Analysis.PairedDiscriminants
