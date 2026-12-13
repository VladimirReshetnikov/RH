import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightDecay

/-! The Hermitian factor at the shifted origin differs from one
by a dyadic error independent of the denominator of the displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayQuadratureAtZero (zero_observation)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiHermitianBasis (normNumerator exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData factorClock factor_at)
open TerminalVacuumJacobiSigmaWeightDecay (small_square observed cost)
open TerminalVacuumJacobiSignedGeometry (realCoordinate size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem radial (U m d c e x y : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (scale : Γ ⊢[PRAAx] le c ((two*d)*e))
    (small : Γ ⊢[PRAAx] le (U*(x+y)) m) :
    Γ ⊢[PRAAx] le (U*((c*(x*x+d*(y*y)))*one))
      (U*(zero*(e*exponentDenominator d (two*m)))+(one+d)*(e*exponentDenominator d (two*m))*one) := by
  have xx := small_square U x m (le_trans (mul_le_mul_left _ (le_add_right _ _)) small) hU
  have yy := small_square U y m (le_trans (mul_le_mul_left _ (le_add_left _ _)) small) hU
  unfold exponentDenominator
  ipra_le 𝔞 U*(𝔞 x^2+𝔞 d*𝔞 y^2)*sl scale+
    2*𝔞 d*𝔞 e*(sl xx+𝔞 d*sl yy)+6*𝔞 d*𝔞 e*𝔞 m^2*(1+𝔞 d)

theorem factor_close (m d t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit t*size u v) m) (late : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 tF j (factorData (two*m) d u v)) qone (cost (one+d)) (unit t) := by
  let p := factorClock d j u v
  have h := coefficient_range d p hd
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hD := Common.one_le_mul _ _ h.andE₁ (denominator_positive d (two*m) hd hN)
  have left := radial (unit t) m d (numerator d p) (denominator p) (zabs (realCoordinate u v))
    (zabs v) (unit_positive t) h.andE₂.andE₂ small
  refine distance_congr (factor_at _ _ _ _ _).eqSymm (zero_observation one p (le_refl _))
    (.eqRefl _) (.eqRefl _) (observed p t _ _ _ _ _ (le_trans late (le_add_right _ _)) hD (le_refl _) left ?_)
  ipra_le!

#print axioms factor_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightFactor
