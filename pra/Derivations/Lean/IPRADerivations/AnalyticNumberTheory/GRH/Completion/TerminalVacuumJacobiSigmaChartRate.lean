import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartIdentity

/-! Convergence to one for the weighted sigma section divided by
the physical step. The radius is uniform in the refinement m, and the
observation clock can be increased independently after the step is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 186000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiSigmaChartIdentity (ratioF ratio ratio_identity)
open TerminalVacuumJacobiSigmaUniformUnit (nameF data unit_rate)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (t : PTm n) := binaryLength ((two+one)*unit t)
def radius (d H t : PTm n) := TerminalVacuumJacobiSigmaUniformUnit.radius d H (precision t)
def clock (m d H t : PTm n) (u v : ZT n) :=
  precision t + TerminalVacuumJacobiSigmaUniformUnit.clock m d H (precision t) u v

private theorem pass (f g : PR 2) (x y t j : PTm n)
    (late : Γ ⊢[PRAAx] le (precision t) j)
    (eq : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 g j y) qone one (unit (precision t))) :
    Γ ⊢[PRAAx] distanceBounded (ap2 f j x) qone one (unit t) := by
  have hp := unit_positive (Γ := Γ) (precision t)
  have e := distance_radius_mono_den hp (unit_monotone late) (cross_diagonal_at j eq)
  exact distance_radius_mono _ _ _ _ _ _ hp (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct ((two+one)*unit t)).andE₁)
    (distance_triangle_same _ _ _ _ _ _ hp e near)

theorem normalized_ratio (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t)*size u v) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 ratioF j (ratio m d H u v)) qone one (unit t) :=
  pass ratioF nameF _ _ t j (le_trans (le_add_right _ _) late)
    (ratio_identity m d H u v hm hd step)
    (unit_rate m d H (precision t) j u v hm hd hH step small (le_trans (le_add_left _ _) late))

#print axioms normalized_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartRate
