import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNameScale

/-! Refine the half-period and the damping height simultaneously.
The admissible relative radius then depends only on d and the
requested accuracy. The derivative on the right retains its
original data at denominator two for every refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 285000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUniformSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_tri zabs_scale zabs_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiLocalStepBudget (neighborhood)
open TerminalVacuumJacobiNamedDerivative (quotient_at derivativeBits quotientBits)
open TerminalVacuumJacobiQuotientName (nameF nameData)
open TerminalVacuumJacobiSigmaChartZero (derivativeF derivativeData)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

def slope (m d H : PTm n) (u v : ZT n) :=
  nameData (m*two) d (m*H) (scaled m Z1) (scaled m Z0) u v

def sampleBits (m d t : PTm n) (u v : ZT n) :=
  quotientBits (m*two) d t u v+derivativeBits t+t

theorem zero_band (m : PTm n) :
    Γ ⊢[PRAAx] zabs (scaled m Z0) ≐ zero :=
  (zabs_congr (ZT.toZ_eq (signed_scale m Z0))).eqTrans ((zabs_scale _ _).eqTrans
    ((congrMul (.eqRefl m) (zabs_ofNat _)).eqTrans (mul_zero m)))

private theorem inside (m d H t : PTm n) (u v : ZT n)
    (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] le (unit (neighborhood d one t)*size u v) m) :
    Γ ⊢[PRAAx] le (zabs (scaled m Z0+v)) (m*H) := by
  have hs := le_trans (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (size u v) (unit_positive (neighborhood d one t)))) small
  have hv : Γ ⊢[PRAAx] le (zabs v) m := le_trans (le_add_left _ _) hs
  have a : Γ ⊢[PRAAx] le (zabs (scaled m Z0+v)) (zabs (scaled m Z0)+zabs v) := zabs_tri (ZT.toZ_add _ _)
  have b := le_congr (.eqRefl _) ((congrAdd (zero_band m) (.eqRefl _)).eqTrans (zero_add _)) a
  exact le_trans b (le_trans hv (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left m hH)))

theorem slope_at (m d H t k : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (neighborhood d one t)*size u v) m)
    (late : Γ ⊢[PRAAx] le (sampleBits m d t u v) k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF k (slope m d H u v))
      (ap2 derivativeF k (derivativeData d H)) (one+two) (unit t) := by
  have hN := Common.one_le_mul _ _ hm Common.one_le_two
  have hq : Γ ⊢[PRAAx] le (quotientBits (m*two) d t u v+derivativeBits t) k := le_trans (le_add_right _ _) late
  have grid := le_trans small (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left m Common.one_le_two))
  have early (x : PTm n) : Γ ⊢[PRAAx] le (zabs (scaled m Z0)) x :=
    le_congr (zero_band m).eqSymm (.eqRefl _) (zero_le x)
  have e := quotient_at (m*two) d (m*H) one t k k (scaled m Z1) (scaled m Z0) u v hN hd
    step grid (early _) (inside _ _ _ _ _ _ hH small) (early _)
    (le_trans (le_add_right _ _) hq) (le_trans (le_add_left _ _) hq)
  have band : Γ ⊢[PRAAx] le (zabs (Z0 : ZT n)) (two*one) :=
    le_congr (zabs_ofNat zero).eqSymm (.eqRefl _) (zero_le _)
  have scale := TerminalVacuumJacobiNameScale.derivative m two d H one Z1 Z0 hm Common.one_le_two hd band
  have ht := unit_positive (Γ := Γ) t
  exact distance_triangle_same _ _ _ _ _ _ ht e
    (distance_radius_mono_den ht (unit_monotone (le_trans (le_add_left _ _) late)) (cross_diagonal_at k scale))

#print axioms zero_band
#print axioms slope_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUniformSlope
