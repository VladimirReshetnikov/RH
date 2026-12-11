import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightWeightScaling
import IPRADerivations.Core.OrderTactics

/-! Pointwise change of variable in an original Gaussian right-edge cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianExponentialReference (recode_fixed)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at recode_congr)
open GaussianNameEquivalence (cross_at point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same distance_two_errors_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedCell)
open TwistThetaRightPhase (rawPhase)
open TwistThetaRightWeightScaling (weightedPowerF weightedPowerData weighted_dilation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightClock (r s B a V k : PTm n) : PTm n :=
  exponent (multiplyModulus constantF powerF (radiusPoint k V) (powerData s B a V)) r

theorem weight_at (r s B a V k : PTm n) :
    Γ ⊢[PRAAx] ap2 weightedPowerF r (weightedPowerData s B a V k) ≐
      qmul (radiusPoint k V) (rawPhase (weightClock r s B a V k) s B a V) := by
  let c := weightClock r s B a V k
  let m := radiusPoint k V
  let v := rawPhase c s B a V
  exact (multiply_at constantF powerF m (powerData s B a V) r).eqTrans
    ((recode_congr (qmul_congr (constant_at c m) (.eqRefl v))).eqTrans
      (recode_fixed _ (qmul_canonical (Γ := Γ) m v)))

def imageData (s B a V k : PTm n) : PTm n :=
  multiplyData weightedPowerF powerF (weightedPowerData s B (a*k) V k)
    (powerData (shifted s B) B one k)

def imageClock (r s B a V k : PTm n) : PTm n :=
  exponent (multiplyModulus weightedPowerF powerF (weightedPowerData s B (a*k) V k)
    (powerData (shifted s B) B one k)) r

theorem image_at (r s B a V k : PTm n) :
    let c := imageClock r s B a V k
    Γ ⊢[PRAAx] ap2 (multiplyF weightedPowerF powerF) r (imageData s B a V k) ≐
      qmul (qmul (radiusPoint k V) (rawPhase (weightClock c s B (a*k) V k) s B (a*k) V))
        (rawPhase c (shifted s B) B one k) := by
  intro c
  let x := weightedPowerData s B (a*k) V k
  let y := powerData (shifted s B) B one k
  have read := weight_at (Γ := Γ) c s B (a*k) V k
  exact (multiply_at weightedPowerF powerF x y r).eqTrans
    ((recode_congr (qmul_congr read (.eqRefl (ap2 powerF c y)))).eqTrans
      (recode_fixed _ (qmul_canonical _ _)))

/-- Read one cell on the dilated mesh with the reciprocal Dirichlet power
kept visible at the actual product clock. The Gaussian sample is shared. -/
def dilatedCell (i k V j p z r w B : PTm n) : PTm n :=
  let a := succ i
  let K := succ k
  let s := shifted w B
  let c := imageClock r s B a V K
  let time := qmul (radiusPoint K V) (rawPhase (weightClock c s B (a*K) V K) s B (a*K) V)
  qmul (rawPhase c (shifted s B) B one K) (qmul time (sample (K*a) V j z p))

/-- Apply the original positive-time dilation at the actual right endpoint
and keep the exact Gaussian observation while paying the power clocks. -/
theorem cell_dilation (i k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] distanceBounded (namedCell i k V j p z r w B)
      (dilatedCell i k V j p z r w B) (two+two*V) (V*unit r) := by
  let a := succ i
  let K := succ k
  let s := shifted w B
  let g := sample (K*a) V j z p
  let m := radiusPoint one V
  let nearClock := weightClock r s B a V one
  let c := imageClock r s B a V K
  let t := qmul (radiusPoint K V) (rawPhase (weightClock c s B (a*K) V K) s B (a*K) V)
  let coeff := rawPhase c (shifted s B) B one K
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hU := unit_positive (Γ := Γ) r
  have hD := positive_product _ _ hV hU
  have src : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source s B a V := .andI hB (.andI ha hV)
  have clock : Γ ⊢[PRAAx] le r nearClock := le_add_right _ _
  have late := point_at_later powerF (powerData s B a V) r nearClock (power_regular s B a V src) clock
  have base := distance_mul_left hV hU (radius_bounded one V hV) late
  have read := weight_at (Γ := Γ) r s B a V one
  have first := distance_congr (.eqRefl _) read.eqSymm (one_mul two) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD base)
  have dilation := weighted_dilation s B a V K hB ha hV hK
  have moved := distance_two_errors_same hU (cross_at _ _ _ _ r r dilation)
  have second := distance_radius_mono _ _ _ _ (two*V) (V*unit r) hU hD (by ipra_le!) moved
  have joined := distance_triangle_same _ _ _ _ _ _ hD first
    (distance_congr (.eqRefl _) (image_at r s B a V K) (.eqRefl _) (.eqRefl _) second)
  have gauss := (sample_bounds (K*a) V j z p (positive_product _ _ hK ha) hV hj).andE₁
  have transported := GaussianRationalRoundedPower.multiply_distance_bound g _ _ _ _ hD gauss joined
  have original : Γ ⊢[PRAAx] qmul g (qmul m (rawPhase r s B a V)) ≐ namedCell i k V j p z r w B :=
    qmul_commutative _ _
  have dilated : Γ ⊢[PRAAx] qmul g (qmul t coeff) ≐ dilatedCell i k V j p z r w B :=
    (qmul_commutative _ _).eqTrans
      ((qmul_congr (qmul_commutative t coeff) (.eqRefl g)).eqTrans (qmul_associative coeff t g))
  exact distance_congr original dilated (.eqRefl _) (.eqRefl _) transported

#print axioms weight_at
#print axioms image_at
#print axioms cell_dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedCell
