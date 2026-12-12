import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPowers
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The actual sampled generator has uniformly separated proper
powers at a clock that also pays its period comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision separation_denominator_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (qone power bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumCyclotomicPowers (generator observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (P : PTm n) := two*separationDenominator P

def precision (P t : PTm n) := t+binaryLength (denominator P)

def clock (P t : PTm n) :=
  phasePrecisionFloor (separationPrecision P)+TerminalVacuumCyclotomicPowers.clock P (precision P t)

theorem denominator_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denominator P) :=
  GaussianRationalHorner.positive_product _ _ (le_succ_self one) (separation_denominator_positive P hP)

/-- At every late observation, all proper positive powers of every
unit-labelled generator stay at least `1 / denominator P` from one. -/
theorem proper_power (p P a k t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k P)
    (hp : Γ ⊢[PRAAx] le (clock P t) p) :
    Γ ⊢[PRAAx] lower (qsub (power (generator p P a) k) qone) one (denominator P) := by
  let s := precision P t
  let x := power (generator p P a) k
  let y := observed p P a k
  have apart := TerminalVacuumRamanujanUnit.primitive_sample_at p P a k (separationPrecision P) hP unitAct hk small
    (le_refl _) (le_trans (le_add_right _ _) hp)
  have near := TerminalVacuumCyclotomicPowers.uniform_at p P a k P s hP (le_of_lt small) (le_trans (le_add_left _ _) hp)
  have equal : Γ ⊢[PRAAx] qsub (qsub x qone) (qsub y qone) ≐ qsub x y := by ipra_gauss_eq
  have translated : Γ ⊢[PRAAx] distanceBounded (qsub x qone) (qsub y qone) one (unit s) :=
    bound_congr equal.eqSymm (.eqRefl _) (.eqRefl _) near
  have enough : Γ ⊢[PRAAx] le (denominator P) (unit s) :=
    le_trans (binary_length_correct (denominator P)).andE₁
      (pw_le_pw_exp (le_succ_self one) (le_add_left _ _))
  exact GaussianBoundedInverseApartness.lower_under_half_error _ _ _ _ _ _
    (separation_denominator_positive P hP) (unit_positive s) apart translated
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm enough)

/-- The same uniform clock makes the period power close to one. -/
theorem period (p P a t : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock P t) p) :
    Γ ⊢[PRAAx] distanceBounded (power (generator p P a) P) qone one (unit (precision P t)) :=
  TerminalVacuumCyclotomicPowers.period p P a (precision P t) hP (le_trans (le_add_left _ _) hp)

#print axioms proper_power
#print axioms period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicSeparation
