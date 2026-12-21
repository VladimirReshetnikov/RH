import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScaledIntegerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds

/-! # The squared determinant and its lower bound after scalar multiplication -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_multiply natCode_congr)
open PairedDiscriminants (magnitude)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalSupMetric (denominatorOf)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one scaled_det_square_eq)
open RationalLocalInversion (scaleMat)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z m d : PTm n}

theorem integer_square_exact {x : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] multiply x x ≐ natCode (magnitude x * magnitude x) :=
  RationalAbsoluteProduct.integer_square_exact den

theorem scaled_det_exact (M : PTm n) (int : Γ ⊢[PRAAx] integerMatrix Z m) :
    let D := pw M m * magnitude (determinant Z m)
    let X := determinant (scaleMat (natCode M) Z m m) m
    Γ ⊢[PRAAx] multiply X X ≐ natCode (D*D) := by
  have base := integer_square_exact (determinant_denominator_one Z m int)
  exact (scaled_det_square_eq M Z m).eqTrans ((multiply_congr (.eqRefl _) base).eqTrans
    ((natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring))))

theorem scaled_det_floor (M : PTm n) (int : Γ ⊢[PRAAx] integerMatrix Z m)
    (floor : Γ ⊢[PRAAx] le d (magnitude (determinant Z m))) :
    Γ ⊢[PRAAx] rationalLE (natCode ((pw M m*d)*(pw M m*d)))
      (multiply (determinant (scaleMat (natCode M) Z m m) m)
        (determinant (scaleMat (natCode M) Z m m) m)) := by
  have bound := mul_le_mul_left (pw M m) floor
  exact rationalLE_congr (.eqRefl _) (scaled_det_exact M int).eqSymm
    (natCode_order _ _ (Common.mul_le_mul bound bound))

#print axioms scaled_det_exact
#print axioms scaled_det_floor

end LeanProofs.IPRA.Analysis.RationalMetricPairing
