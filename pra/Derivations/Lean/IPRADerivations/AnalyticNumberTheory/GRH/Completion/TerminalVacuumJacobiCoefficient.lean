import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSqrtPiSnapshot

/-! The Gaussian coefficient of the principal Jacobi section uses the
original positive pi observation and a bounded-search square root of
the twist prime. The resulting rational coefficient is at least two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SquareRootRelationalCandidates (candidate candidate_lower candidate_upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def root (d p : PTm n) := candidate d one p

def numerator (d p : PTm n) := piNumerator p*root d p
def denominator (p : PTm n) := piDenominator p*(two*unit p)

/-- The native bounded-search square root has one grid-cell uncertainty. -/
theorem root_bracket (d p : PTm n) :
    let H := unit p
    let R := root d p
    Γ ⊢[PRAAx] le (R*R) (d*(H*H)) ⋏ le (d*(H*H)) (succ R*succ R) := by
  intro H R
  have small := candidate_lower d one p (Γ := Γ) (le_refl one)
  have big := candidate_upper d one p (Γ := Γ) (le_refl one)
  change Γ ⊢[PRAAx] le (one*R*R) (d*(H*H)) at small
  change Γ ⊢[PRAAx] le (d*(H*H)) (one*succ R*succ R) at big
  exact .andI (le_congr (by ipra_ring) (.eqRefl _) small) (le_congr (.eqRefl _) (by ipra_ring) big)

theorem root_range (d p : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let H := unit p
    let R := root d p
    Γ ⊢[PRAAx] le (two*H) R ⋏ le R (d*H) := by
  intro H R
  have hH := unit_positive (Γ := Γ) p
  have bounds := root_bracket (Γ := Γ) d p
  have smaller : Γ ⊢[PRAAx] le (succ ((two*H)*(two*H))) (d*(H*H)) := by
    have atLeastOne := Common.one_le_mul H H hH hH
    ipra_le (𝔞 H)^2*sl hd+sl atLeastOne
  have strict := Common.lt_of_sq_lt (lt_of_lt_of_le smaller bounds.andE₂)
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans (by ipra_le!) hd
  have upper : Γ ⊢[PRAAx] le (d*(H*H)) ((d*H)*(d*H)) := by
    have e := mul_le_mul_left d hd1
    ipra_le (𝔞 H)^2*sl e
  exact .andI (Order.le_of_lt_succ strict) (Common.le_of_sq_le (le_trans bounds.andE₁ upper))

/-- The actual Jacobi Gaussian ratio has a positive denominator, is at
least two, and admits a fixed upper scale of twice the twist prime. -/
theorem coefficient_range (d p : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] le one (denominator p) ⋏
      le (two*denominator p) (numerator d p) ⋏ le (numerator d p) ((two*d)*denominator p) := by
  have hp := pi_guard (Γ := Γ) p
  have rr := root_range d p hd
  have loc := Common.one_le_mul (Γ := Γ) two (unit p) Common.one_le_two (unit_positive p)
  have lower := Common.mul_le_mul hp.andE₂ rr.andE₁
  have upper := Common.mul_le_mul (pi_sample_upper p) rr.andE₂
  exact .andI (Common.one_le_mul _ _ hp.andE₁ loc)
    (.andI (le_congr (by unfold denominator; ipra_ring) (.eqRefl _) lower)
      (le_congr (.eqRefl _) (by unfold denominator; ipra_ring) upper))

/-- The coefficient is the literal native pi observation multiplied by
the rational observation of half the positive square root. -/
theorem coefficient_at (d p x : PTm n) :
    Γ ⊢[PRAAx] radiusPoint (numerator d p) (denominator p) ≐
      qmul (ap2 GaussianGammaHalfPiName.nameF p x) (radiusPoint (root d p) (two*unit p)) := by
  have hp := (pi_guard (Γ := Γ) p).andE₁
  have hB := Common.one_le_mul (Γ := Γ) two (unit p) Common.one_le_two (unit_positive p)
  exact (radius_multiply (piNumerator p) (piDenominator p) (root d p) (two*unit p) hp hB).eqSymm.eqTrans
    (qmul_congr (pi_sample_at p x).eqSymm (.eqRefl _))

#print axioms root_bracket
#print axioms coefficient_range
#print axioms coefficient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficient
