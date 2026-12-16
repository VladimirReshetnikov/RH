import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Extracting a positive integral factor from a nonzero minor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {M b k : PTm n}

theorem normalized_minor (int : Γ ⊢[PRAAx] integerMatrix M b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant M b))
    (div : Γ ⊢[PRAAx] dvd k (magnitude (determinant M b))) (hk : Γ ⊢[PRAAx] le one k) :
    let d := quo (magnitude (determinant M b)) k
    Γ ⊢[PRAAx] le one d ⋏ rationalEq (scalarAbs (determinant M b)) (natCode (k*d)) := by
  intro d
  have eq := eq_of_dvd' (Common.pos_of_one_le hk) div
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) eq nz)
  exact .andI pos (rationalEq_trans (abs_integer _ (determinant_denominator_one M b int))
    (rationalEq_of_eq (natCode_congr eq)))

#print axioms normalized_minor

end LeanProofs.IPRA.Analysis.RationalCoupled
