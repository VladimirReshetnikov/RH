import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridRadialRate
import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.GaussianProductStability
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.DiophantineNumberTheory.KhinchinReduced
import IPRADerivations.Foundations.PowerTactics

/-! Pay the signed box error at the actual native row query. The dyadic
budget for the cutoff absorbs the polynomial dependence on the volume,
even when the dimension is an internal variable. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory
open GaussianCoefficientNameBounds (unit)
open GaussianProductStability (power_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalSchurGaussianGridRadialRate (error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (D : PTm n) := succ D*(D+num 4)
def budget (D : PTm n) := (num 5+error D)*unit D
def precision (D k : PTm n) := threshold D+(k+binaryLength (budget D))

private theorem power_endpoint (D T : PTm n) (ht : Γ ⊢[PRAAx] le (threshold D) T) :
    Γ ⊢[PRAAx] le (pw T D) (unit T) := by
  let h := quo T (succ D)
  let j := succ h
  have divisor := (.eqRefl (succ D) : Γ ⊢[PRAAx] succ D ≐ succ D)
  have floor : Γ ⊢[PRAAx] le (D+num 4) h := Division.le_quo_of_mul_le divisor ht
  have small : Γ ⊢[PRAAx] le (num 4) j := by ipra_le! with [floor] using [h,j]
  have width : Γ ⊢[PRAAx] le T (j*j) := by
    have dj : Γ ⊢[PRAAx] le (succ D) j := by ipra_le! with [floor] using [h,j]
    have before := le_of_lt (Division.lt_mul_succ_quo (x := T) divisor)
    exact le_trans before (mul_le_mul_right j dj)
  have sq : Γ ⊢[PRAAx] le (j*j) (unit j) := KhinchinReduced.sq_le_two_pow small
  have upper := pw_le_pw D (le_trans width sq)
  have paid : Γ ⊢[PRAAx] le (D*j) T :=
    le_trans (by ipra_le! with [floor] using [j]) (Division.mul_quo_le (x := T) divisor)
  have powerEq : Γ ⊢[PRAAx] pw (unit j) D ≐ unit (D*j) := by unfold unit; ipra_pow_eq
  exact le_trans (le_congr (.eqRefl _) powerEq upper) (GaussianExponentialReference.unit_monotone paid)

/-- The precise signed-grid error can be made one requested dyadic
unit. The axis query has the original form p+T plus nonnegative slack. -/
theorem paid (D k p q C E T : PTm n)
    (hp : Γ ⊢[PRAAx] le (precision D k) p) (hT : Γ ⊢[PRAAx] le p T)
    (hC : Γ ⊢[PRAAx] le C (E*T)) (hq : Γ ⊢[PRAAx] le (p+T) q) :
    Γ ⊢[PRAAx] le (((num 5+error D)*pw (two*C) D)*unit k) (unit q*pw E D) := by
  let A := num 5+error D
  let B := budget D
  let F := pw E D
  have need : Γ ⊢[PRAAx] le (k+binaryLength B) p := le_trans (le_add_left _ _) hp
  have index : Γ ⊢[PRAAx] le (threshold D) T := le_trans (le_add_right _ _) (le_trans hp hT)
  have poly := power_endpoint D T index
  have bw := mul_le_mul_left (unit k) (binary_length_correct (Γ := Γ) B).andE₁
  have funded : Γ ⊢[PRAAx] le (B*unit k) (unit p) :=
    le_trans (le_congr (by ipra_ring) ((pw_add two k (binaryLength B)).eqSymm) bw)
      (GaussianExponentialReference.unit_monotone need)
  have weighted : Γ ⊢[PRAAx] le (pw (two*C) D) (F*(unit D*pw T D)) := by
    have c := pw_le_pw D (mul_le_mul_left two hC)
    have eq : Γ ⊢[PRAAx] pw (two*(E*T)) D ≐ F*(unit D*pw T D) := by
      dsimp only [F]
      unfold unit
      ipra_pow_eq with [power_product two (E*T) D,power_product E T D]
    exact le_congr (.eqRefl _) eq c
  have all := mul_le_mul_right (A*unit k) weighted
  have grow := mul_le_mul_left F (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono funded poly)
  have scale : Γ ⊢[PRAAx] le ((A*pw (two*C) D)*unit k) (F*(unit p*unit T)) := by
    refine le_trans (le_congr (by ipra_ring) ?_ all) grow
    dsimp only [B,budget,A]
    ipra_ring
  exact le_trans scale (le_congr (congrMul (.eqRefl F) (pw_add two p T)) (by ipra_ring)
    (mul_le_mul_left F (GaussianExponentialReference.unit_monotone hq)))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridClock
