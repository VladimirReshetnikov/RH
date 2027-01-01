import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoefficientSpan
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells

/-! # Integral generators of the flag subspace

The coefficient table takes values in the actual integer lattice.
Padding to the common degree introduces only canonical zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (isIntCell_of_integral subst_isIntCell)
open GaussianIntegerCells (integerRect integerRow subst_integerRect)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (canonical_congr)
open SourceCoefficientReductionIntegralCoefficients (coefficient_table_integral)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalNullFrame (filling_coefficient_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_table_integer (F b d m H : PTm n) :
    Γ ⊢[PRAAx] integerRect (coefficientTable F b d m H) m (succ H) := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_isIntCell,subst_cell,subst_coefficientTable]
  have h := Order.le_of_lt_succ hj
  exact isIntCell_of_integral (canonical_congr (coefficient_table_at _ _ _ _ _ _ _ hi h)
    (filling_coefficient_canonical _ _ _ _)) (coefficient_table_integral _ _ _ _ _ _ _ hi h)

theorem flag_integer (D d : PTm n) :
    Γ ⊢[PRAAx] integerRect (flagTable D d) (retainedFillingCount D d) (succ (flagDegree D d)) :=
  coefficient_table_integer _ _ _ _ _

theorem labelled_integer (g : PTm 2) (D E d M y : PTm n) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] integerRect (flagTable L d) (retainedFillingCount D d) (succ (flagDegree L d)) := by
  have h := flag_integer (Γ := Γ) (labelled g D E d M y) d
  ipra_rw [labelled_count g D E d M y] at h using [subst_integerRect]
  exact h

#print axioms coefficient_table_integer
#print axioms flag_integer
#print axioms labelled_integer

end LeanProofs.IPRA.Analysis.GaussianFillingAction
