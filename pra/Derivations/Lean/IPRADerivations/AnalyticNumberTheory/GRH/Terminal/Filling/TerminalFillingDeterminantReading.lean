import IPRADerivations.Analysis.LinearAlgebra.StandardModel.RuntimeDeterminantPermutationReading
import IPRADerivations.Analysis.LinearAlgebra.StandardModel.RuntimeDeterminantSignReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingLeibnizReading
import IPRADerivations.Algebra.MarkedKronecker
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The filling table specializes ordinary products of minors

Reindex the checked Leibniz expansion by the actual retained-word
bijection and compare the sign on each word. The label matrix
then specializes entrywise under the ordinary Kronecker ring map.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDeterminantReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_pw)
open StandardGaussianFiniteFolds (prefix_coefficient_outside)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell signPoint)
open RuntimeDeterminantPermutationReading (retainedEquiv retainedPermutation retainedPermutation_digit eval_entry)
open RuntimeDeterminantSignReading (read_signPoint_eq_sign)
open TerminalFillingLeibnizReading (minorPolynomial fillingReference read_filling_table read_filling_polynomial)
open TerminalFillingPolynomialMinor (exponentAt)
open TerminalFillingPolynomialProduct (fillingPolynomial)
open TerminalFillingPolynomialRows (coefficientTable)
open TerminalMarkedKronecker
  (specialize digitsBound linearIndependent_specialize linearIndependent_coefficient_rows)

open scoped Fm BigOperators

variable {k : ℕ}

/-- The univariate power matrix at the actual selected labels. -/
noncomputable def powerMatrix (E b m : PTm k) (e : Fin k → ℕ) :
    Matrix (Fin (termValue m e)) (Fin (termValue m e)) (Polynomial ℂ) :=
  fun r j => Polynomial.X ^ termValue (exponentAt E b (num r.val) (num j.val)) e

private theorem exponent_congr_model (E b r s j : PTm k) (e : Fin k → ℕ)
    (hr : termValue r e = termValue s e) :
    termValue (exponentAt E b r j) e = termValue (exponentAt E b s j) e := by
  simp only [exponentAt,eval_pw,cell,eval_entry,hr]

set_option maxHeartbeats 200000 in
theorem minorPolynomial_det (E b m : PTm k) (e : Fin k → ℕ) :
    minorPolynomial E b m e = (powerMatrix E b m e).det := by
  classical
  unfold minorPolynomial
  rw [← Fin.sum_univ_eq_sum_range, Matrix.det_apply', ← Equiv.sum_comp (retainedEquiv m e)]
  refine Finset.sum_congr rfl fun s _ => ?_
  let σ := retainedPermutation m e s
  let w := wordCode m (num s.val)
  have rd (i : Fin (termValue m e)) : termValue (digit m w (num i.val)) e = (σ i).val :=
    (retainedPermutation_digit m e s i).symm
  change Polynomial.C (readGaussian (signPoint m w) e) *
      (∏ i ∈ Finset.range (termValue m e), Polynomial.X ^
        termValue (exponentAt E b (digit m w (num i)) (num i)) e) =
    ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) * (∏ i : Fin (termValue m e),
      Polynomial.X ^ termValue (exponentAt E b (num (σ i).val) (num i.val)) e)
  have signEq : Polynomial.C (readGaussian (signPoint m w) e) =
      ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) := by
    rw [read_signPoint_eq_sign m w e σ rd, Polynomial.C_eq_intCast]
  have termsEq : (∏ i ∈ Finset.range (termValue m e), (Polynomial.X : Polynomial ℂ) ^
        termValue (exponentAt E b (digit m w (num i)) (num i)) e) =
      ∏ i : Fin (termValue m e), Polynomial.X ^
        termValue (exponentAt E b (num (σ i).val) (num i.val)) e := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (fun j : ℕ => (Polynomial.X : Polynomial ℂ) ^ j)
      (exponent_congr_model E b _ (num (σ i).val) _ e ((rd i).trans (eval_num _ e).symm))
  exact congrArg₂ (· * ·) signEq termsEq

/-- E's original labels lie among the chosen variables. -/
def labelsIn (E m : PTm k) (e : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ r j : Fin (termValue m e), termValue (cell E (num r.val) (num j.val)) e < N

/-- The original selected variable matrix, with no substitution yet. -/
noncomputable def variableMatrix (E m : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : labelsIn E m e N) :
    Matrix (Fin (termValue m e)) (Fin (termValue m e)) (MvPolynomial (Fin N) ℂ) :=
  fun r j => MvPolynomial.X ⟨termValue (cell E (num r.val) (num j.val)) e,h r j⟩

theorem minorPolynomial_specialize (E b m : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : labelsIn E m e N) :
    minorPolynomial E b m e = specialize (termValue b e) (variableMatrix E m e h).det := by
  rw [minorPolynomial_det, RingHom.map_det]
  congr 1
  ext r j
  simp [powerMatrix, variableMatrix, exponentAt, eval_pw]

private abbrev selected (F : PTm k) (i : ℕ) : PTm k := entry F (num i)

/-- Every label in every selected column lies among the same variables. -/
def fillingLabelsIn (F d : PTm k) (e : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ s : Fin (termValue d e), labelsIn (fstT (selected F s.val)) (sndT (selected F s.val)) e N

/-- The original multivariate product of the determinants of the selected variable matrices. -/
noncomputable def markingPolynomial (F d : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : fillingLabelsIn F d e N) :
    MvPolynomial (Fin N) ℂ :=
  ∏ s : Fin (termValue d e), (variableMatrix (fstT (selected F s.val)) (sndT (selected F s.val)) e (h s)).det

theorem fillingReference_specialize (F b d : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : fillingLabelsIn F d e N) :
    fillingReference F b d e = specialize (termValue b e) (markingPolynomial F d e h) := by
  unfold fillingReference markingPolynomial
  rw [map_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  exact minorPolynomial_specialize (fstT (selected F s.val)) b (sndT (selected F s.val)) e (h s)

/-- Read an actual coded row coefficient as the corresponding coefficient of the specialized
original multivariate product of minors. -/
theorem read_marked_coefficient (F b d count H i j : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (labels : fillingLabelsIn (entry F i) d e N)
    (hi : termValue i e < termValue count e) (hj : termValue j e ≤ termValue H e) :
    readGaussian (cell (coefficientTable F b d count H) i j) e =
      (specialize (termValue b e) (markingPolynomial (entry F i) d e labels)).coeff (termValue j e) := by
  rw [read_filling_table F b d count H i j e hi hj, fillingReference_specialize (entry F i) b d e labels]

/-- Read an entry using its finite row and column indices. -/
theorem read_marked_coefficient_fin (F b d count H : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (i : Fin (termValue count e)) (j : Fin (termValue H e + 1))
    (labels : fillingLabelsIn (entry F (num i.val)) d e N) :
    readGaussian (cell (coefficientTable F b d count H) (num i.val) (num j.val)) e =
      (specialize (termValue b e) (markingPolynomial (entry F (num i.val)) d e labels)).coeff j.val := by
  simpa only [eval_num] using
    read_marked_coefficient F b d count H (num i.val) (num j.val) e labels
      (by simpa only [eval_num] using i.isLt)
      (by simpa only [eval_num] using Nat.le_of_lt_succ j.isLt)

/-- A specialized marking has zero coefficients beyond the computed polynomial buffer. -/
theorem marking_coefficient_outside (F b d : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (labels : fillingLabelsIn F d e N) (j : ℕ)
    (hj : termValue (length (fillingPolynomial F b d)) e ≤ j) :
    (specialize (termValue b e) (markingPolynomial F d e labels)).coeff j = 0 := by
  rw [← fillingReference_specialize F b d e labels, ← read_filling_polynomial]
  exact prefix_coefficient_outside _ e _ j hj

/-- If the original multivariate marking is independent, so are the rows of the actual coded
coefficient table covering its whole stored horizon. -/
theorem actual_coefficient_rows_independent (F b d count H : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (labels : ∀ i : Fin (termValue count e), fillingLabelsIn (selected F i.val) d e N)
    (digits : ∀ i : Fin (termValue count e), digitsBound (termValue b e) (markingPolynomial (selected F i.val) d e (labels i)))
    (cover : ∀ i : Fin (termValue count e),
      termValue (length (fillingPolynomial (selected F i.val) b d)) e ≤ termValue H e + 1)
    (independent : LinearIndependent ℂ (fun (i : Fin (termValue count e)) => markingPolynomial (selected F i.val) d e (labels i))) :
    LinearIndependent ℂ (fun (i : Fin (termValue count e)) (j : Fin (termValue H e + 1)) =>
      readGaussian (cell (coefficientTable F b d count H) (num i.val) (num j.val)) e) := by
  refine linearIndependent_coefficient_rows (linearIndependent_specialize digits independent)
    (fun i j => read_marked_coefficient_fin F b d count H e i j (labels i)) ?_
  exact fun i j hj => marking_coefficient_outside (selected F i.val) b d e (labels i) j
    ((cover i).trans hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDeterminantReading
