import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartRate

/-! Recover a positive lower bound for the actual normalized sigma
candidate from the unit derivative of its weighted local section.
Each available native multiplier has an explicit sample bound. -/

set_option autoImplicit false
set_option maxHeartbeats 218000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPunctured

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_near_one factor_lower)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiply_at multiplyModulus)
open GaussianNameBounds (U U_positive sample_bound)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TerminalVacuumJacobiSigmaChartIdentity (ratioF ratio stepF stepData sectionF sectionData)
open TerminalVacuumJacobiSigmaChartRate (normalized_ratio radius clock)
open TerminalVacuumJacobiSigmaNormalize (weightF weight sigmaF sigma weight_name)
open TerminalVacuumJacobiSignedGeometry (size)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tick (f g : PR 2) (x y j : PTm n) := exponent (multiplyModulus f g x y) j

private theorem remove (f g : PR 2) (x y j B : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] lower (ap2 (multiplyF f g) j (multiplyData f g x y)) one B) :
    Γ ⊢[PRAAx] lower (ap2 g (tick f g x y j) y) one (B*U f x) := by
  let k := tick f g x y j
  have eq := ((multiply_at (Γ := Γ) f g x y j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f k x) (ap2 g k y)))).eqTrans (qmul_commutative _ _)
  exact factor_lower _ _ _ _ _ hb (U_positive _ _)
    (lower_congr eq (.eqRefl _) (.eqRefl _) h) (sample_bound f x k hf)

def bound (m d H : PTm n) (u v : ZT n) :=
  (two*U stepF (stepData m d u v))*U weightF (weight m d H u v)

def sample (m d H j : PTm n) (u v : ZT n) :=
  let k := tick stepF sectionF (stepData m d u v) (sectionData m d H u v) j
  tick weightF sigmaF (weight m d H u v) (sigma m d H u v) k

theorem sigma_lower (m d H j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H one)*size u v) m)
    (late : Γ ⊢[PRAAx] le (clock m d H one u v) j) :
    Γ ⊢[PRAAx] lower (ap2 sigmaF (sample m d H j u v) (sigma m d H u v)) one (bound m d H u v) := by
  have near := normalized_ratio m d H one j u v hm hd hH step small late
  have pay : Γ ⊢[PRAAx] le two (unit one) := RationalClosure.succ_le_two_pow one
  have low := lower_near_one _ (distance_radius_mono_den Common.one_le_two pay near)
  have hs : Γ ⊢[PRAAx] pointCN stepF (stepData m d u v) :=
    TerminalVacuumJacobiReciprocalStepName.point_name d _ u v (Common.one_le_mul _ _ hm Common.one_le_two) hd step
  have core := remove stepF sectionF _ (sectionData m d H u v) j two hs Common.one_le_two low
  exact remove weightF sigmaF _ (sigma m d H u v) _ _ (weight_name m d H u v hm hd)
    (Common.one_le_mul _ _ Common.one_le_two (U_positive _ _)) core

#print axioms sigma_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPunctured
