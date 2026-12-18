import IPRADerivations.Foundations.StandardModel.StandardBinaryLength
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation

/-!
# Primitive-recursive quartic Taylor budgets

The existing finite binary-length search computes the strict dyadic
exponents in the Taylor degree and shared coefficient precision formulas.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorBudgets

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRootSchedule (binaryLength)
open StandardArithmetic (eval_add eval_mul eval_succ eval_zero eval_pw)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open QuarticCharacterReading (eval_qchP)
open scoped Fm

variable {n : ℕ}

/-- The first positive exponent whose power of two strictly exceeds the input. -/
def strictBinaryLength (x : PTm n) : PTm n :=
  Foundations.StrictBinaryLength.strictBinaryLength x

/-- The report degree with the modulus supplied directly. -/
def termCountFor (q J k : PTm n) : PTm n :=
  let a := anchor J
  let M := pw two (num 11)*succ q*pw (succ a) two
  let ν := pw two (num 7)*a
  ν*(k+strictBinaryLength (two*M*ν))

/-- A common coefficient precision for the same explicit modulus. -/
def coefficientPrecisionFor (q J k : PTm n) : PTm n :=
  let N := termCountFor q J k
  succ k+strictBinaryLength (succ N*pw (succ (anchor J)) N)

def termCount (m J k : PTm n) : PTm n := termCountFor (qchP m) J k

def coefficientPrecision (m J k : PTm n) : PTm n := coefficientPrecisionFor (qchP m) J k

ipra_subst strictBinaryLength [Foundations.StrictBinaryLength.subst_strictBinaryLength]
ipra_subst termCountFor [LeanProofs.IPRA.PTm.subst_num,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst coefficientPrecisionFor [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst termCount [qchP]
ipra_subst coefficientPrecision [qchP]

section ObjectPositivity

variable {Γ : List (Fm PTm n)}

/-- Every successful strict binary-length search has a positive exponent. -/
theorem strictBinaryLength_positive (x : PTm n) : Γ ⊢[PRAAx] le one (strictBinaryLength x) :=
  Foundations.StrictBinaryLength.strictBinaryLength_positive x

/-- The squared form of the integer anchor used by the disk estimates. -/
theorem anchor_eq_square (J : PTm n) :
    Γ ⊢[PRAAx] anchor J ≐ num 1024*((J+num 12)*(J+num 12)) :=
  congrMul (pw_numeral 2 10) (Common.pw_two _)

/-- The literal anchor is at least its constant factor. -/
theorem anchor_at_least_1024 (J : PTm n) : Γ ⊢[PRAAx] le (num 1024) (anchor J) := by
  have hbase : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left _ J)
  exact le_congr (Common.mul_one_right _) (anchor_eq_square J).eqSymm
    (mul_le_mul_left (num 1024) (Common.one_le_mul _ _ hbase hbase))

/-- The literal integer anchor is positive in iPRA. -/
theorem anchor_positive (J : PTm n) : Γ ⊢[PRAAx] le one (anchor J) :=
  le_trans (Common.one_le_succ (num 1023)) (anchor_at_least_1024 J)

/-- The scheduled Taylor table always has at least one retained term. -/
theorem termCountFor_positive (q J k : PTm n) : Γ ⊢[PRAAx] le one (termCountFor q J k) := by
  unfold termCountFor
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (GaussianFactorBudget.power_positive two (num 7) Common.one_le_two) (anchor_positive J))
    (le_trans (strictBinaryLength_positive _) (le_add_left _ k))

theorem termCount_positive (m J k : PTm n) : Γ ⊢[PRAAx] le one (termCount m J k) :=
  termCountFor_positive (qchP m) J k

end ObjectPositivity

/-- The bounded binary search reads back the ceiling of the base-two logarithm. -/
theorem read_binaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (binaryLength x) e = Nat.clog 2 (termValue x e) :=
  Foundations.StrictBinaryLength.read_binaryLength x e

/-- Exact readback of the bounded binary search at every natural input. -/
theorem read_strictBinaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (strictBinaryLength x) e = (Nat.log 2 (termValue x e)).succ :=
  Foundations.StrictBinaryLength.read_strictBinaryLength x e

/-- The compiled term count reads at the same report height and modulus. -/
theorem read_termCountFor (q J k : PTm n) (e : Fin n → ℕ) :
    termValue (termCountFor q J k) e =
      QuarticTaylorApproximation.terms (termValue q e) (termValue J e) (termValue k e) := by
  unfold termCountFor QuarticTaylorApproximation.terms QuarticTaylorApproximation.magnitude
    CauchyDegreeBudget.terms
  simp only [eval_add,eval_mul,eval_succ,eval_zero,eval_pw,eval_numeral,eval_anchor,read_strictBinaryLength]
  norm_num

theorem read_coefficientPrecisionFor (q J k : PTm n) (e : Fin n → ℕ) :
    termValue (coefficientPrecisionFor q J k) e =
      QuarticTaylorComputedApproximation.coefficientPrecision
        (termValue q e) (termValue J e) (termValue k e) := by
  unfold coefficientPrecisionFor QuarticTaylorComputedApproximation.coefficientPrecision
  simp only [eval_succ,eval_pw,eval_mul,eval_add,eval_anchor,read_termCountFor,read_strictBinaryLength]

theorem read_termCount (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (termCount m J k) e =
      QuarticTaylorApproximation.terms (4*termValue m e+1) (termValue J e) (termValue k e) := by
  rw [termCount,read_termCountFor,eval_qchP]

theorem read_coefficientPrecision (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (coefficientPrecision m J k) e =
      QuarticTaylorComputedApproximation.coefficientPrecision
        (4*termValue m e+1) (termValue J e) (termValue k e) := by
  rw [coefficientPrecision,read_coefficientPrecisionFor,eval_qchP]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorBudgets
