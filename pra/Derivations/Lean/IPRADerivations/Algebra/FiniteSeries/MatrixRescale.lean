import IPRADerivations.Algebra.FiniteSeries.MatrixRowProgram
import IPRADerivations.Algebra.FiniteSeries.ScalarSeriesRescale

/-! # Recover a matrix substitution at any scale from a scalar coefficient

The exponent of the parameter is the degree recorded in the word
address. The matrix entries may be arbitrary elements of the algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_body_forms (q F R S d L m M : PTm n) :
    Γ ⊢[PRAAx] linearForms matrixRowBody q F d L m (formData q F R S d L M) := by
  unfold linearForms
  ipra_enter [_hi] using [subst_formData,subst_wordLength]
  ipra_rw [matrix_row_at] using [subst_jetSupport,subst_wordHomogeneous]
  exact .andI (network_form_support _ _ _ _ _ _ _ _) (network_form_homogeneous _ _ _ _ _ _ _ _)

theorem matrix_product_rescale (f : PTm 2) (q F R S X d L m M y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] wordRescale q F R S d L X
      (matrixProduct q F R S d L m M (scalarPowerSeries f q F R S (coeffUnit q F R S) (succ d) y)) ≐
      matrixProduct q F R S d L m M (scalarPowerSeries f q F R S X (succ d) y) :=
  (rescale_form_product _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR (matrix_body_forms _ _ _ _ _ _ _ _)
    (rescale_scalar_power_series _ _ _ _ _ _ _ _ hq hF hR)).andE₂

theorem matrix_rescale_scalar (f : PTm 2) (q F R S X d L m M y i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (ha : Γ ⊢[PRAAx] entry (matrixProduct q F R S d L m M
      (scalarPowerSeries f q F R S (coeffUnit q F R S) (succ d) y)) i ≐
      coeffScale q F a (coeffUnit q F R S)) :
    Γ ⊢[PRAAx] entry (matrixProduct q F R S d L m M (scalarPowerSeries f q F R S X (succ d) y)) i ≐
      coeffScale q F a (coeffPower q F R S X (quo i (wordBlock d L))) := by
  refine (entry_congr (matrix_product_rescale _ _ _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm (.eqRefl _)).eqTrans ?_
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) ha).eqTrans (power_mul_scalar_unit _ _ _ _ _ _ _ hq hF hR)

#print axioms matrix_body_forms
#print axioms matrix_product_rescale
#print axioms matrix_rescale_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
