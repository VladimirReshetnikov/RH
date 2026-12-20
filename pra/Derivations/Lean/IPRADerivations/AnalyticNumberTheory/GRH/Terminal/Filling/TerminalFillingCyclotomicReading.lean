import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedCoefficientBudget
import IPRADerivations.Analysis.Polynomials.Interpolation.RootsOfUnitySampling

/-!
# Root-of-unity samples of the original filling polynomials

The literal shared coefficient horizon supports an alternative family of
specializations at roots of unity. The same original variable substitution
and the existing integer-grid coefficient table determine these values.
This is a standard-model bridge for the evaluation vectors underlying the
short-column normalization in the source proof.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicReading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussian (readGaussian)
open TerminalFillingDeterminantReading
  (fillingLabelsIn markingPolynomial read_marked_coefficient_fin marking_coefficient_outside)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)
open TerminalMarkedCoefficientBudget (common_horizon_covers)
open TerminalMarkedKronecker (specialize specialize_eval)

export LeanProofs.IPRA.Analysis.RootsOfUnitySampling
  (unitNode unit_node_injective mapped_unit_node_power_norm polynomial_eq_of_unit_samples
    unitSampleMap unit_sample_map_injective unitSampleEquiv unit_sample_map_at)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The actual marked polynomial fits within the literal horizon of the shared table. -/
theorem marking_specialization_fits (F B b d r s : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (i : Fin (termValue s e)) (labels : fillingLabelsIn (entry B (num i.val)) d e N) :
    (specialize (termValue b e) (markingPolynomial (entry B (num i.val)) d e labels)).natDegree ≤
      termValue (commonHorizon F B b d r s) e := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact marking_coefficient_outside (entry B (num i.val)) b d e labels j
    ((common_horizon_covers F B b d r s e i).trans (Nat.succ_le_of_lt hj))

/-- The exact existing coefficient entries evaluated at one unit node. -/
noncomputable def coefficientUnitSample (F B b d r s : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) : ℂ :=
  ∑ a : Fin (termValue (commonHorizon F B b d r s) e + 1),
    readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s)) (num i.val) (num a.val)) e *
      unitNode (termValue (commonHorizon F B b d r s) e) j ^ a.val

/-- This value is the original product of selected minors at the same label powers, with a unit
node in place of the integer node used for coefficient extraction. -/
theorem read_coefficient_unit_sample (F B b d r s : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (i : Fin (termValue s e)) (labels : fillingLabelsIn (entry B (num i.val)) d e N)
    (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := termValue (commonHorizon F B b d r s) e
    let y := fun a : Fin N => unitNode H j ^ (termValue b e) ^ a.val
    coefficientUnitSample F B b d r s e i j = MvPolynomial.eval y (markingPolynomial (entry B (num i.val)) d e labels) := by
  intro H y
  let p := specialize (termValue b e) (markingPolynomial (entry B (num i.val)) d e labels)
  have bound : p.natDegree < H+1 := Nat.lt_succ_of_le (marking_specialization_fits F B b d r s e i labels)
  rw [← specialize_eval, Polynomial.eval_eq_sum_range' bound, ← Fin.sum_univ_eq_sum_range]
  unfold coefficientUnitSample
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (· * unitNode H j ^ a.val)
    (read_marked_coefficient_fin B b d s (commonHorizon F B b d r s) e i a labels)

/-- The alternative sampling leaves the independence of the actual coefficient rows intact. -/
theorem coefficient_unit_sample_independent (F B b d r s : PTm k) (e : Fin k → ℕ)
    (h : LinearIndependent ℂ (fun (i : Fin (termValue s e))
      (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) =>
        readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s)) (num i.val) (num j.val)) e)) :
    LinearIndependent ℂ (coefficientUnitSample F B b d r s e) := by
  exact LeanProofs.IPRA.Analysis.RootsOfUnitySampling.linearIndependent_unit_samples
    (termValue (commonHorizon F B b d r s) e) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicReading
