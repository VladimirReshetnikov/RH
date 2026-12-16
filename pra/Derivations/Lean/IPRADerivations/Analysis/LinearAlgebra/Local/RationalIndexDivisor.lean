import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerDivisor

/-! # Divisibility of an integral index from a determinant factorization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndexDivisor

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalIntegerDivisor (magnitude_product right_factor)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {F S A r p q : PTm n}

theorem index (hf : Γ ⊢[PRAAx] integerMatrix F r) (hs : Γ ⊢[PRAAx] integerMatrix S p)
    (ha : Γ ⊢[PRAAx] integerMatrix A q) (nz : Γ ⊢[PRAAx] nonzero (determinant A q))
    (prod : Γ ⊢[PRAAx] rationalEq (multiply (determinant F r) (determinant S p)) (determinant A q)) :
    Γ ⊢[PRAAx] dvd (magnitude (determinant S p)) (magnitude (determinant A q)) ⋏
      le (magnitude (determinant S p)) (magnitude (determinant A q)) := by
  have eq := magnitude_product hf hs prod (abs_integer _ (determinant_denominator_one A q ha))
  have bound := right_factor nz eq
  exact .andI (dvd_of_eq' (Common.pos_of_one_le bound.andE₂) (eq.eqSymm.eqTrans (mul_comm _ _)))
    bound.andE₁

#print axioms index

end LeanProofs.IPRA.Analysis.RationalIndexDivisor
