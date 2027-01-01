import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableAddress

/-! # Total degree of every nonzero flag coefficient

The word predicate checks both the digit sum and that re-encoding
the digits gives the original column index. This excludes spurious
copies of a monomial even if the table has extra padding. -/

set_option autoImplicit false
set_option maxHeartbeats 625000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word word_of_counts)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadMassFibers (covers)
open TerminalDiagramRadix (diagramDegree diagramRadix marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)
open TerminalFillingProductAction (retainedFillingCount fillingValid)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingTraceLabelCounts (full_trace_height_sum)
open TerminalNullFrame.MonomialValue (filling_address)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N i j H E M y : PTm n} {g : PTm 2}

def flagBuffer (D d H : PTm n) :=
  coefficientTable (increasingPolynomials D d) (diagramRadix D d) d (retainedFillingCount D d) H

ipra_subst flagBuffer

theorem flag_support (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (succ H))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N)
    (live : Γ ⊢[PRAAx] neg (cell (flagBuffer D d H) i j ≐ qzero)) :
    Γ ⊢[PRAAx] word (succ (diagramDegree D d)) N j (diagramDegree D d) := by
  let F := entry (increasingPolynomials D d) i
  have read := coefficient_table_at (increasingPolynomials D d) (diagramRadix D d) d _ _ _ _
    hi (Order.le_of_lt_succ hj)
  have hit : Γ ⊢[PRAAx] coefficientSupported F (diagramRadix D d) d j :=
    .impI (live.wk.impE (read.wk.eqTrans Prf.hyp0))
  have addr := filling_address F _ _ _ _ labels hit
  have total := (full_trace_height_sum (Γ := Γ) F d).eqTrans
    (marked_degree_eq D (increasingFillings D d) d _ i hi)
  exact word_of_counts _ _ _ _ _ addr.andE₁ (addr.andE₂.eqTrans total) (le_succ_self _)

theorem labelled_support (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j (succ H))
    (live : Γ ⊢[PRAAx] neg (cell (flagBuffer (labelled g D E d M y) d H) i j ≐ qzero)) :
    let t := diagramDegree (labelled g D E d M y) d
    Γ ⊢[PRAAx] word (succ t) (coordinateCount E M) j t :=
  flag_support (lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi) hj
    (labelled_range hd c h hi) live

#print axioms subst_flagBuffer
#print axioms flag_support
#print axioms labelled_support

end LeanProofs.IPRA.Analysis.GaussianFillingAction
