import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoefficientSpan
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelRange
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerSpecialization
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPaddedCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumn

/-! # Sampling a flag coefficient table along a power curve

Read the polynomial coefficients in increasing exponent order. On
a grouped diagram the length of the assignment is exactly the sum of
the squared group dimensions, independently of the number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDegreePadding (padded_length)
open GaussianPowerColumn (powerColumn power_dot)
open GaussianRationalHorner (evaluate)
open GaussianRationalMatrixFiniteSums (scalarDot)
open TerminalFillingPaddedCoefficients (subst_paddedBuffer padded_exponent_at padded_value)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon filling_polynomial_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_power_dot (F b d r H z i : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (hH : Γ ⊢[PRAAx] le (fillingHorizon (entry F i) b d) H) :
    Γ ⊢[PRAAx] scalarDot (coefficientTable F b d r H) (powerColumn z (succ H)) (succ H) i zero ≐
      evaluate (fillingPolynomial (entry F i) b d) z := by
  refine Prf.eqTrans ?_ (padded_value _ H z (filling_polynomial_length _ _ _) hH)
  refine power_dot z _ _ H i (padded_length _ _ _ _ _) ?_
  ipra_enter [hj] with [hi] using [subst_paddedBuffer, subst_coefficientTable]
  have he := Order.le_of_lt_succ hj
  exact (coefficient_table_at _ _ _ _ _ _ _ hi he).eqTrans (padded_exponent_at _ _ _ he).eqSymm

#print axioms filling_power_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPowerColumn (powerColumn)
open GaussianRationalMatrixFiniteSums (scalarDot)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadColumnBasis.Short (filling_power_dot)
open SpreadMassFibers (covers)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingPolynomialRows (degree_le_list_horizon)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalNullFrame.MinorSubst (powerVector power_specialization)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M y i N : PTm n} {g : PTm 2}

theorem flag_power_value (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (bounds : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N) :
    let width := succ (flagDegree D d)
    Γ ⊢[PRAAx] scalarDot (flagTable D d) (powerColumn z width) width i zero ≐
      cell (samples D (powerVector (diagramRadix D d) z N) d) i zero := by
  have size := degree_le_list_horizon (increasingPolynomials D d) (diagramRadix D d) d _ i hi
  refine (filling_power_dot _ _ _ _ _ z _ hi size).eqTrans ?_
  exact (power_specialization _ _ _ z _ bounds).eqSymm.eqTrans
    (samples_at D (powerVector (diagramRadix D d) z N) d hd hi).eqSymm

theorem labelled_power_value (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    let width := succ (flagDegree L d)
    Γ ⊢[PRAAx] scalarDot (flagTable L d) (powerColumn z width) width i zero ≐
      cell (samples L (powerVector (diagramRadix L d) z (coordinateCount E M)) d) i zero :=
  flag_power_value z (labelled_valid g E M y hd)
    (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi) (labelled_range hd c h hi)

#print axioms flag_power_value
#print axioms labelled_power_value

end LeanProofs.IPRA.Analysis.GaussianFillingAction
