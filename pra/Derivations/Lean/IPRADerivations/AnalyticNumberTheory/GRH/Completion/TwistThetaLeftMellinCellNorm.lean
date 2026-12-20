import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPowerNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightedNormVariation
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! The sampled squared norm of the original left Mellin cell is at
most its detector squared norm plus a computable observation allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinCellNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianExponentialRealPart (squarePrecision)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalNormSquareTransport (value actual_squared_norm product_value)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (add multiply order_of_representations)
open RationalGaussianEmbedding (embed embed_multiply scalarZero scalar_recode_represents)
open RationalSupMetric (numeratorOf denominatorOf)
open TwistThetaLeftMellinPowerNorm (halfReal original_square_sample)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A finite distance on two embedded scalars yields an upper scalar
order with its full rational error allowance. -/
theorem upper_from_axis_distance (x y C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (near : Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) C D) :
    Γ ⊢[PRAAx] rationalLE x (add y (fraction C D)) := by
  let X := denominatorOf x
  let Y := denominatorOf y
  let a := numeratorOf x
  let b := numeratorOf y
  have hX := denominator_positive (Γ := Γ) x
  have hY := denominator_positive (Γ := Γ) y
  have upper := RationalValueBounds.upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hD near)
  have repX := RationalRepresentations.represents_self (Γ := Γ) x
  have repY := RationalRepresentations.represents_self (Γ := Γ) y
  have axisX := GaussianRationalHorner.scalar_congr (fst_pair (RationalArithmetic.recode x) scalarZero).eqSymm
    (ZT.derive rfl) (.eqRefl X) (scalar_recode_represents x a X repX)
  have axisY := GaussianRationalHorner.scalar_congr (fst_pair (RationalArithmetic.recode y) scalarZero).eqSymm
    (ZT.derive rfl) (.eqRefl Y) (scalar_recode_represents y b Y repY)
  have signed := RationalRepresentedUpper.to_signed (fstT (embed x)) (fstT (embed y)) a b X Y C D axisX axisY upper
  have newRep := RationalRepresentations.represents_add y (fraction C D) b (ZT.ofNat C) Y D
    repY (fraction_represents C D hD)
  apply order_of_representations _ _ a _ X (Y*D) repX newRep hX (positive_product _ _ hY hD)
  exact PolynomialBisection.zle_congr
    (by simp only [RationalRepresentedUpper.left, ZT.toZ_mul, ZT.toZ_ofNat])
    (by simp only [RationalRepresentedUpper.right, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        ring) signed

/-- The exact theta row may be supplied independently from the power
clock. Its bound pays the full error that enters the sampled square. -/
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
      (actual_squared_norm v)).eqTrans (embed_multiply _ _).eqSymm)
  exact upper_from_axis_distance _ _ _ _ (positive_product _ _ hDD hP)
    (distance_congr readActual readWeight (mul_comm (A*A) two) (.eqRefl _) nearProduct)

#print axioms upper_from_axis_distance
#print axioms original_cell_squared_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinCellNorm
