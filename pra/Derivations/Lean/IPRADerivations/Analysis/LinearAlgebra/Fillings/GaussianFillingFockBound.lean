import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoefficientNorm
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFactorialNormBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda

/-! # The factorial multiplier is bounded in terms of the number of boxes

A padded buffer row has the same mass as its polynomial. Bounding
both the mass and the factorial by t^t gives the cubic bound, even
when the interpolation grid is far larger than the diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (fact_le_pow)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingExtension (fits)
open GaussianIntegerCells (rowMass rowMass_coefficientNorm coefficientRow)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalLowCoefficientConvolution (subst_exponentCoefficient)
open RationalArgmin (rationalLE_congr)
open RationalOrderLaws (le_of_natCode_le)
open TerminalDiagramRadix (diagramDegree diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial fillingHorizon
  subst_fillingHorizon filling_polynomial_length)
open TerminalFillingPolynomialRows (coefficient_table_at degree_le_list_horizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d H i : PTm n}

theorem buffer_row (H : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let F := entry (increasingPolynomials D d) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] coefficientRow (flagBuffer D d H) i (succ H) (fillingPolynomial F b d)
      (fillingHorizon F b d) := by
  dsimp only [coefficientRow]
  ipra_enter [he] with [hi] using [subst_retainedFillingCount,subst_entry,subst_increasingPolynomials,
    subst_diagramRadix,subst_cell,subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon,
    subst_flagBuffer]
  exact coefficient_table_at _ _ _ _ _ _ _ hi (Order.le_of_lt_succ he)

theorem buffer_mass (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (size : Γ ⊢[PRAAx] le (flagDegree D d) H) :
    let t := diagramDegree D d
    Γ ⊢[PRAAx] le (rowMass (flagBuffer D d H) i (succ H)) (pw t t) := by
  have width := le_trans (degree_le_list_horizon (increasingPolynomials D d)
    (diagramRadix D d) d _ _ hi) size
  have eq := rowMass_coefficientNorm (coefficient_table_integer _ _ _ _ _) hi
    (buffer_row H hi) (filling_polynomial_length _ _ _) (Order.succ_le_succ width)
  exact le_of_natCode_le (rationalLE_congr eq.eqSymm (.eqRefl _) (flag_row_norm hi))

theorem rowNorm_bound (N : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (size : Γ ⊢[PRAAx] le (flagDegree D d) H) :
    let t := diagramDegree D d
    Γ ⊢[PRAAx] le (rowNorm D d N i H) (pw (pw t t) (num 3)) :=
  GaussianFactorialNorm.norm_cube _ _ (fact_le_pow _) (buffer_mass hi size)

theorem fockMultiplier_bound (g : PTm 2) (E M y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    let t := diagramDegree (labelled g D E d M y) d
    Γ ⊢[PRAAx] le (fockMultiplier g D E d M y) (pw (pw t t) (num 3)) :=
  rowNorm_bound _ (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm
    (seedIndex_spec hd fit).andE₁) (le_add_right _ _)

#print axioms buffer_row
#print axioms buffer_mass
#print axioms rowNorm_bound
#print axioms fockMultiplier_bound

end LeanProofs.IPRA.Analysis.GaussianFillingAction
