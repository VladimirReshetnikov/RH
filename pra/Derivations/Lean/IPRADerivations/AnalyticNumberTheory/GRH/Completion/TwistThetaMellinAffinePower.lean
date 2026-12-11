import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinFrozenPower
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianAffineExponentialFold
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Original positive-time Mellin weights in centered affine coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinAffinePower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (rowValue)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient powerF powerData source)
open GaussianRationalHorner (ofGaussian qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaMellinFrozenPower (precision cutoff logSample original_power_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The polynomial variable is `s−1/2`. The named Mellin power is `u^(s−1)`. -/
def centered (z D : PTm n) : PTm n := qsub (ofGaussian z D) (radiusPoint one two)
def affineRow (w ell : PTm n) : PTm n := pairT w (pairT (qnegative (qmul (radiusPoint one two) ell)) ell)

ipra_subst centered
ipra_subst affineRow

theorem row_at_centered (K w ell z D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rowValue K (affineRow w ell) (centered z D) ≐
      qmul w (scalarSum (qmul (coefficient z D) ell) K) := by
  let Q := affineRow w ell
  let I := qnegative (qmul (radiusPoint one two) ell)
  have hWeight : Γ ⊢[PRAAx] fstT Q ≐ w := fst_pair _ _
  have pack : Γ ⊢[PRAAx] sndT Q ≐ pairT I ell := snd_pair _ _
  have hSlope := (congrSnd pack).eqTrans (snd_pair I ell)
  have hIntercept := (congrFst pack).eqTrans (fst_pair I ell)
  have exponent : Γ ⊢[PRAAx] qadd (qmul ell (centered z D)) I ≐ qmul (coefficient z D) ell := by
    ipra_gauss_eq with [hD] using [centered, coefficient, I, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]
  have read := (qadd_congr (qmul_congr hSlope (.eqRefl (centered z D))) hIntercept).eqTrans exponent
  have sumRead : Γ ⊢[PRAAx] scalarSum (qadd (qmul (sndT (sndT Q)) (centered z D)) (fstT (sndT Q))) K ≐
      scalarSum (qmul (coefficient z D) ell) K := by
    ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [read, .eqRefl K]
  exact qmul_congr hWeight sumRead

/-- Compare the actual weighted original Mellin row with its stored polynomial row. -/
theorem weighted_power_distance (z D a b M L p C W w : PTm n)
    (hs : Γ ⊢[PRAAx] source z D a b) (hM : Γ ⊢[PRAAx] bounded (coefficient z D) M one)
    (hL : Γ ⊢[PRAAx] le (GaussianNameBounds.U GaussianPositiveRationalLogarithm.logF
      (GaussianPositiveRationalLogarithm.data a b)) L)
    (hW : Γ ⊢[PRAAx] le one W) (hw : Γ ⊢[PRAAx] bounded w C W) :
    Γ ⊢[PRAAx] distanceBounded (qmul w (ap2 powerF (precision M p) (powerData z D a b)))
      (rowValue (cutoff M L p) (affineRow w (logSample M L p a b)) (centered z D))
      (C*num 3) (W*unit p) :=
  GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
    (row_at_centered (cutoff M L p) w (logSample M L p a b) z D hs.andE₁).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hW (unit_positive p) hw (original_power_distance z D a b M L p hs hM hL))

#print axioms weighted_power_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinAffinePower
