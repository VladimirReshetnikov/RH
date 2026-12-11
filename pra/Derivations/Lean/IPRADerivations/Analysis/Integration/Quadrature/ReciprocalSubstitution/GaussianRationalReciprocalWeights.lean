import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCells
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! Quantitative transfer of a nonnegative harmonic quadrature row
through reversal of a positive-time cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalWeights

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalReciprocalCells (imageWidth image_lower_relative_width)
open RationalAlgebra (multiply_congr multiply_monotone₂)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original right-endpoint harmonic weight is at most the
reciprocal left-endpoint harmonic weight. This is the orientation
needed for an upper bound on the folded absolute Mellin integral. -/
theorem reciprocal_right_weight_le (V a b : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] rationalLE (fraction (monus b a) b)
      (multiply (imageWidth V a b) (fraction b V)) := by
  have hb := le_trans ha hab
  have scale := mul_le_mul_left (monus b a) hab
  have bound := fraction_order _ _ _ _ hb ha (le_congr (mul_comm _ _) (.eqRefl _) scale)
  exact rationalLE_congr (.eqRefl _) (image_lower_relative_width V a b hV ha hab).eqSymm bound

/-- A row majorant for normalized theta magnitude survives reversal and
the harmonic weighting, without an extra discretization error. -/
theorem reciprocal_weighted_row_le (V a b old upper : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hOld : Γ ⊢[PRAAx] sign old) (near : Γ ⊢[PRAAx] rationalLE old upper) :
    Γ ⊢[PRAAx] rationalLE (multiply (fraction (monus b a) b) old)
      (multiply (multiply (imageWidth V a b) (fraction b V)) upper) := by
  let w := fraction (monus b a) a
  have read := image_lower_relative_width V a b hV ha hab
  have positive : Γ ⊢[PRAAx] sign w :=
    nonnegative_of_representation _ _ _ ha (fraction_represents _ _ ha)
  have weight := rationalLE_congr (.eqRefl _) read (reciprocal_right_weight_le V a b hV ha hab)
  exact rationalLE_congr (.eqRefl _) (multiply_congr read.eqSymm (.eqRefl _))
    (multiply_monotone₂ _ _ _ _ hOld positive weight near)

#print axioms reciprocal_weighted_row_le

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalWeights
