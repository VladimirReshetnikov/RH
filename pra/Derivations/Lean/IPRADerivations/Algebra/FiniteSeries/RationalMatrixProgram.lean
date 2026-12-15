import IPRADerivations.Algebra.FiniteSeries.RationalMatrixReduction

/-! # Construct both tables of linear forms from one rational matrix

The rational input is a sequence of rows. Prime integrality is required
only inside the given rectangle. The modular program uses its entrywise
reduction and the rational evaluator uses the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalMatrixBody : PTm 2 :=
  let t := fstT (var 1)
  rationalFormRow (fstT t) (sndT t) (entry (sndT (var 1)) (var 0))

def rationalMatrixForms (d U L A : PTm n) :=
  sequence rationalMatrixBody L (pairT (pairT d U) A)
ipra_subst rationalMatrixForms [subst_sequence]

theorem rational_matrix_at (d U L A i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (rationalMatrixForms d U L A) i ≐ rationalFormRow d U (entry A i) := by
  refine (sequence_decode rationalMatrixBody hi).eqTrans ?_
  ipra_eval [rationalMatrixBody,subst_rationalFormRow,subst_entry]

variable [Coefficients] [ModularCoefficients]

theorem uniform_matrix_row (p k F R S X d U L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hu : Γ ⊢[PRAAx] coeffUnit (pw p k) F zero zero ≐ coeffUnit (pw p k) F R S)
    (hi : Γ ⊢[PRAAx] lt i L) (ha : Γ ⊢[PRAAx] coefficients p (entry A i) U) :
    Γ ⊢[PRAAx] uniformPrefix p k F R S X zero (wordLength d U)
      (entry (rationalMatrixForms d U L A) i)
      (networkForm (pw p k) F R S d U (residueMatrix p k F R S L U A) i) := by
  unfold networkForm
  ipra_rw [rational_matrix_at d U L A i hi,residue_matrix_at p k F R S L U A i hi]
    using [subst_uniformPrefix,subst_linearForm]
  exact uniform_form_row _ _ _ _ _ _ _ _ _ _ hp hq hF hR hu
    (uniform_residue_row _ _ _ _ _ _ _ _ hp ha)

theorem integral_matrix_forms {Δ : List (Fm PTm 1)} (p k F R S X d U L A : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hq : Δ ⊢[PRAAx] le two (pw p k)) (hF : Δ ⊢[PRAAx] le one F)
    (hR : Δ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hu : Δ ⊢[PRAAx] coeffUnit (pw p k) F zero zero ≐ coeffUnit (pw p k) F R S)
    (ha : Δ ⊢[PRAAx] integralRows p A L U) :
    let M := residueMatrix p k F R S L U A
    let g := matrixProgram (pw p k) F R S d U M
    Δ ⊢[PRAAx] integralForms g p k F R S X d U L (rationalMatrixForms d U L A) (var 0) := by
  intro M g
  unfold integralForms
  unfold integralRows at ha
  ipra_enter [hi] with [hp,hq,hF,hR,hu] using [subst_prime,subst_rationalMatrixForms,
    subst_wordLength,subst_coeffUnit,pw]
  rw [inst2_vars]
  unfold g matrixProgram M
  simp only [Syn.shift,subst_residueMatrix,pw,subst_ap2]
  exact uniform_matrix_row _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR hu hi (ha.allOpen.wk.impE hi)

#print axioms uniform_matrix_row
#print axioms rational_matrix_at
#print axioms integral_matrix_forms

end LeanProofs.IPRA.Algebra.FiniteSeries
