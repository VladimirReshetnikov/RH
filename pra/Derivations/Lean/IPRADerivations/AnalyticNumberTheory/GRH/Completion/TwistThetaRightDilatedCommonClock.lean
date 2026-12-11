import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedCell
import IPRADerivations.Core.OrderTactics

/-! The reciprocal coefficient of a dilated column at one common clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedCommonClock

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightDilatedCell (weightClock imageClock dilatedCell)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightPhase (rawPhase phase_bounds)
open TwistThetaRightPower (right_weight_comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_bound (r w B A V : PTm n)
    (src : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B A V)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (rawPhase r (shifted w B) B A V) (two*V+num 11*A) V := by
  let U := unit r
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have hV := src.andE₂.andE₂
  have hD := positive_product V U hV hU
  have unit := (phase_bounds r w B A V src hw).andE₁
  have base := bounded_product_one_right hV (radius_bounded A V hV) unit
  have scaled := bounded_radius_mono _ _ _ (A*U) (V*U) hV hD (by ipra_le!) base
  have both := norm_from_distance_same hD (right_weight_comparison r w B A V src hw) scaled
  have pay : Γ ⊢[PRAAx] le ((two*V+num 10*A+A*U)*V) ((two*V+num 11*A)*(V*U)) := by
    have mul := mul_le_mul_left (two*V+num 10*A) hU
    apply le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right V (add_le_add₂ mul (le_refl (A*U))))
  exact bounded_radius_mono _ _ _ _ _ hD hV pay both

def timeCell (i k V j p z r w B : PTm n) : PTm n :=
  let a := succ i
  let K := succ k
  let s := shifted w B
  let c := imageClock r s B a V K
  let t := rawPhase (weightClock c s B (a*K) V K) s B (a*K) V
  qmul (qmul (radiusPoint K V) t) (sample (K*a) V j z p)

def coefficient (k r w B : PTm n) : PTm n :=
  rawPhase r (shifted (shifted w B) B) B one (succ k)

/-- The same reciprocal power at the original precision r can be used
for every index of the column. -/
theorem coefficient_retime (i k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (dilatedCell i k V j p z r w B)
      (qmul (coefficient k r w B) (timeCell i k V j p z r w B))
      ((succ k*(two*V+num 11*(succ i*succ k)))*two) ((V*V)*unit r) := by
  let a := succ i
  let K := succ k
  let s := shifted w B
  let c := imageClock r s B a V K
  let t := rawPhase (weightClock c s B (a*K) V K) s B (a*K) V
  let g := sample (K*a) V j z p
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hVV := positive_product _ _ hV hV
  have hU := unit_positive (Γ := Γ) r
  have hTime : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B (a*K) V :=
    .andI hB (.andI (positive_product _ _ ha hK) hV)
  have ht := power_bound (weightClock c s B (a*K) V K) w B (a*K) V hTime hw
  have mesh := bounded_product (radiusPoint K V) t K V (two*V+num 11*(a*K)) V hV hV
    (radius_bounded K V hV) ht
  have gauss := (sample_bounds (K*a) V j z p (positive_product _ _ hK ha) hV hj).andE₁
  have integrand := bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_right hVV mesh gauss)
  have hRecip : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source (shifted s B) B one K :=
    .andI hB (.andI (le_refl one) hK)
  have paid : Γ ⊢[PRAAx] le r c := le_add_right _ _
  have late := point_at_later powerF (powerData (shifted s B) B one K) r c
    (power_regular (shifted s B) B one K hRecip) paid
  exact distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hVV hU integrand late)

#print axioms coefficient_retime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedCommonClock
