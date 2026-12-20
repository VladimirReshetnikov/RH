import IPRADerivations.Analysis.Euler.Integration.GaussianMellinPowerNorm
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianAxisOrder
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormDistance

/-! Multiply a Gaussian rational by a sampled Mellin power on the line
`Re(s) = 1/2`. The squared modulus is bounded by the reciprocal-time
weighted squared norm and a precision-dependent error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMellinCellNorm

open_ipra
open GaussianAxisOrder (upper_from_axis_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianExponentialRealPart (squarePrecision)
open GaussianEuclideanDistanceName (fraction)
open GaussianMellinPowerNorm (halfReal original_square_sample)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalNormSquareTransport (value actual_squared_norm product_value)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianWeightedNormDistance (weighted_as_product)
open GaussianWeightedNormVariation (weightedNorm)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_cell_squared_bound (v p z B a b A D : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (half : Γ ⊢[PRAAx] halfReal z B)
    (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D) :
    let x := powerData z B a b
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul u v))
      (add (weightedNorm v b a) (fraction (two*(A*A)) ((D*D)*unit p))) := by
  intro x u
  let f := GaussianPositiveRationalLogarithm.fraction b a
  have hDD := positive_product D D hD hD
  have hP := unit_positive (Γ := Γ) p
  have square := actual_squared_norm (Γ := Γ) u
  have near : Γ ⊢[PRAAx] distanceBounded (value u) f two (unit p) :=
    distance_congr square.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (original_square_sample p z B a b hs half)
  have bound : Γ ⊢[PRAAx] bounded (value v) (A*A) (D*D) :=
    GaussianRationalReciprocal.bounded_product v (point v) A D A D hD hD cap (point_bound v A D hD cap)
  have nearProduct := GaussianRationalRoundedPower.distance_mul_left hDD hP bound near
  have readActual : Γ ⊢[PRAAx] qmul (value v) (value u) ≐ embed (qnormSq (qmul u v)) :=
    (qmul_commutative _ _).eqTrans ((product_value u v).eqSymm.eqTrans (actual_squared_norm _))
  have readWeight : Γ ⊢[PRAAx] qmul (value v) f ≐ embed (weightedNorm v b a) :=
    (qmul_commutative _ _).eqTrans ((qmul_congr
      (GaussianNaturalFraction.fraction_embedding b a hs.andE₂.andE₁).eqSymm
      (.eqRefl _)).eqTrans (weighted_as_product v b a).eqSymm)
  exact upper_from_axis_distance _ _ _ _ (positive_product _ _ hDD hP)
    (distance_congr readActual readWeight (mul_comm (A*A) two) (.eqRefl _) nearProduct)

#print axioms original_cell_squared_bound

end LeanProofs.IPRA.Analysis.GaussianMellinCellNorm
