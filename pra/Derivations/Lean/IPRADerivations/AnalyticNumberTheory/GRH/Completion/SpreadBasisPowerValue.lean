import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumn
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIncreasingValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

/-! # The retained table on the univariate power curve

Specializing each label to its Kronecker power recovers the original
univariate evaluation. The common horizon may be arbitrarily large
because the coefficient rows are padded with zeros.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianFillingAction (samples samples_at)
open GaussianPolynomialDegreePadding (padded_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPowerColumn (powerColumn power_dot)
open GaussianRationalHorner (evaluate)
open GaussianRationalMatrixFiniteSums (scalarDot)
open TerminalDiagramRadix (diagramRadix diagramLabelCount subst_diagramRadix subst_diagramLabelCount)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPaddedCoefficients (paddedBuffer subst_paddedBuffer padded_exponent_at padded_value)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at
  degree_le_common_left)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon filling_polynomial_length)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector power_vector_at power_specialization)
open TerminalReferenceGram (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerLabels (D d z : PTm n) :=
  powerVector (diagramRadix D d) z (diagramLabelCount D)

ipra_subst powerLabels

theorem power_labels_at (D d z j : PTm n) (hj : Γ ⊢[PRAAx] lt j (diagramLabelCount D)) :
    Γ ⊢[PRAAx] entry (powerLabels D d z) j ≐ GaussianRationalReciprocal.power z (pw (diagramRadix D d) j) :=
  power_vector_at _ _ _ _ hj

theorem filling_power_dot (F b d r H z i : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (hH : Γ ⊢[PRAAx] le (fillingHorizon (entry F i) b d) H) :
    Γ ⊢[PRAAx] scalarDot (coefficientTable F b d r H) (powerColumn z (succ H)) (succ H) i zero ≐
      evaluate (fillingPolynomial (entry F i) b d) z := by
  refine Prf.eqTrans ?_ (padded_value _ H z (filling_polynomial_length _ _ _) hH)
  refine power_dot z _ _ H i (padded_length _ _ _ _ _) ?_
  ipra_enter [hj] with [hi] using [subst_paddedBuffer, subst_coefficientTable]
  have he := Order.le_of_lt_succ hj
  exact (coefficient_table_at _ _ _ _ _ _ _ hi he).eqTrans (padded_exponent_at _ _ _ he).eqSymm

theorem power_value (D z d i : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] scalarDot (increasing D d) (powerColumn z (width D d)) (width D d) i zero ≐
      cell (samples D (powerLabels D d z) d) i zero := by
  have bounds := diagram_labels D (increasingFillings D d) d _ i hi
  have size := degree_le_common_left (increasingPolynomials D d) (marked D d)
    (diagramRadix D d) d _ (count D d) i hi
  refine (filling_power_dot _ _ _ _ _ z _ hi size).eqTrans ?_
  exact (power_specialization _ _ _ z _ bounds).eqSymm.eqTrans
    (samples_at D (powerLabels D d z) d hd hi).eqSymm

#print axioms power_labels_at
#print axioms filling_power_dot
#print axioms power_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
