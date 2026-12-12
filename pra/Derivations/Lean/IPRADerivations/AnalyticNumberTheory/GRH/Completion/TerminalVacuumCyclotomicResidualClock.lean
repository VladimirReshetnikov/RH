import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicCofactorCap

/-! The denominator budget for the complete divisor product gives
an explicit cofinal clock for the actual monic residual. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicResidualClock

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicExactDivides (exactAt)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumCyclotomicCofactorCap (uniformCap cap_positive)
open TerminalVacuumCyclotomicFactor (cofactor)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumCyclotomicSeparation (denominator denominator_positive precision)
open TerminalVacuumCyclotomicMultiplication (rootResidual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorDenominator (P : PTm n) := denominator P*uniformCap P

def productDenominator (P : PTm n) := pw (factorDenominator P) P

def reserve (P t : PTm n) := t+binaryLength (productDenominator P)

def clock (P t : PTm n) := TerminalVacuumCyclotomicSeparation.clock P (reserve P t)

theorem factor_denominator_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (factorDenominator P) :=
  GaussianRationalHorner.positive_product _ _ (denominator_positive P hP) (cap_positive P)

/-- This clock covers all proper factors at once, with the denominator
that multiplies when a factor is taken into the divisor product. -/
theorem proper_factor (k p a j t : PTm n) (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (small : Γ ⊢[PRAAx] lt (succ j) (succ k)) (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p)
    (hexact : Γ ⊢[PRAAx] exactAt j) :
    Γ ⊢[PRAAx] lower (TerminalVacuumCyclotomicFactor.factor j (generator p (succ k) a)) one
      (factorDenominator (succ k)) :=
  TerminalVacuumCyclotomicCofactorCap.proper_factor p (succ k) a j (reserve (succ k) t)
    (Common.one_le_succ k) unitAct small hp hexact

/-- A floor on the complete stored divisor product at the same clock
pays the monic residual to `1 / 2^t` at every later observation. -/
theorem residual (k p a t : PTm n) (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p)
    (hexact : Γ ⊢[PRAAx] exactAt k)
    (floor : Γ ⊢[PRAAx] lower (cofactor k (generator p (succ k) a)) one (productDenominator (succ k))) :
    Γ ⊢[PRAAx] bounded (rootResidual (cyclotomicRow (succ k)) (cyclotomicDegree (succ k)) p (succ k) a)
      one (unit t) := by
  let P := succ k
  let B := productDenominator P
  let e := binaryLength B
  let s := reserve P t
  let E := unit (precision P s)
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le (factor_denominator_positive P (Common.one_le_succ k)) P
  have near := TerminalVacuumCyclotomicFactor.monic_residual k p a s B hp hexact hB floor
  have compare : Γ ⊢[PRAAx] unit e*unit t ≐ unit s :=
    (mul_comm _ _).eqTrans (pw_add two t e).eqSymm
  have enough : Γ ⊢[PRAAx] le (unit s) E := pw_le_pw_exp (le_succ_self one) (le_add_right _ _)
  have paid : Γ ⊢[PRAAx] le (B*unit t) (one*E) :=
    le_trans (le_congr (.eqRefl _) compare (mul_le_mul_right (unit t) (binary_length_correct B).andE₁))
      (le_congr (.eqRefl _) (one_mul E).eqSymm enough)
  exact bounded_radius_mono _ B E one (unit t) (unit_positive _) (unit_positive t) paid near

#print axioms proper_factor
#print axioms residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicResidualClock
