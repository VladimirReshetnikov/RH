import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCofinalMode

/-! The actual degree-one Fourier coefficients satisfy the adjacent
theta recurrence as an equality of native names. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedModeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiplyModulus product_distance)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope multiply_sample_error)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiCofinalMode (nameF data modeArgument budget point_name for_term for_step)
open TerminalVacuumJacobiCoefficient (coefficient_range numerator denominator)
open TerminalVacuumJacobiModeRecurrence (step stepTime next_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def recurrenceF : PR 2 := multiplyF nameF nameF
def recurrenceData (d j : PTm n) := multiplyData nameF nameF (data d (stepTime j)) (data d (modeArgument j))

private def errorBudget (d j : PTm n) :=
  (multiplyModulus nameF nameF (data d (stepTime j)) (data d (modeArgument j))+one)+
    (budget d (stepTime j)*U nameF (data d (modeArgument j))+(two*C)*budget d (modeArgument j))+
    TerminalVacuumJacobiModeRecurrence.budget+budget d (modeArgument (succ j))

ipra_subst recurrenceData
ipra_subst errorBudget [pw]

private theorem recurrence_at (d j k : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded (ap2 recurrenceF k (recurrenceData d j))
      (ap2 nameF k (data d (modeArgument (succ j)))) (errorBudget d j) (unit k) := by
  let X := data d (stepTime j)
  let Y := data d (modeArgument j)
  let A := budget d (stepTime j)
  let B := budget d (modeArgument j)
  let p := phasePrecisionFloor k
  let c := numerator d k
  let e := denominator k
  let R := step p k c e j
  have epos := (coefficient_range d k hd).andE₁
  have E := unit_positive (Γ := Γ) k
  have x := point_name d (stepTime j) hd
  have y := point_name d (modeArgument j) hd
  have h := for_step p k d k k k j hd (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  have g (j' : PTm n) := for_term p k d k k k j' hd (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  have raw := TerminalVacuumJacobiCofinalMode.sample_bound p k c e (stepTime j) epos
  have start := multiply_sample_error nameF nameF X Y k x y
  have compare := product_distance _ R _ _ A B (unit k) _ (two*C) E h (g j)
    (GaussianNameBounds.sample_bound nameF Y k y) raw
  have source := next_term p k c e j k epos (le_refl _) (le_refl _)
  have first := distance_triangle_same _ _ _ _ _ _ E start compare
  have mid := distance_triangle_same _ _ _ _ _ _ E first source
  exact distance_triangle_same _ _ _ _ _ _ E mid
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ E (g (succ j)))

/-- The exact native name at the next half-integer mode equals the
previous coefficient multiplied by the native adjacent multiplier. -/
theorem recurrence (d j : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent recurrenceF nameF (recurrenceData d j) (data d (modeArgument (succ j))) := by
  have x := point_name d (stepTime j) hd
  have y := point_name d (modeArgument j) hd
  refine equivalent_of_envelope _ _ _ _ (errorBudget d j) (multiply_fast _ _ _ _ x y)
    (point_name d (modeArgument (succ j)) hd) ?_
  unfold rawDiagonal
  ipra_enter with [hd] using [subst_errorBudget,subst_recurrenceData,TerminalVacuumJacobiCofinalMode.subst_data,
    TerminalVacuumJacobiCofinalMode.subst_modeArgument]
  ipra_scope k sh Δ
  exact recurrence_at (sh d) (sh j) k hd

#print axioms recurrence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedModeRecurrence
