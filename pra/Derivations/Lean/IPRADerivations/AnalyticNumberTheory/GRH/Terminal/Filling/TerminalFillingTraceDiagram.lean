import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

/-!
# Numerical trace bounds from the actual diagram compiler

The compiler fixes a common variable-label bound and derives a radix
from the original column heights. Every retained trace of a selected
filling uses those bounds, independently of the selected degree.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceDiagram

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open TerminalFillingProductAction (height)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalDiagramRadix (diagramDegree diagramRadix diagramLabelCount subst_diagramLabelCount
  marked_column_height marked_degree_eq marked_label_lt_count)
open TerminalFillingPolynomialMinor (selectedLabelWord selected_label_at)
open TerminalFillingSupportTrace (traceWord coefficientSupported)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (factorLabels subst_factorLabels factorHeight subst_factorHeight
  traceLabelsBound traceHeightSum full_trace_height_sum)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (sourceRowLayout traceOrdinals supported_degree_is_projected_row_code supported_degree_top_choices
  coefficient_above_row_projection_zero)
open TerminalBorderingColumns (columnCount exponentRadix)
open TerminalBorderingProjectedExponent (projectedRowCode upperRowCode topChoices)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 240000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The trace total height of the actual marked filling is the
original diagram degree. -/
theorem marking_trace_height (D P d C i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] traceHeightSum (entry (diagramPolynomials D P d C) i) d d ≐ diagramDegree D d :=
  (full_trace_height_sum _ _).eqTrans (marked_degree_eq D P d C i hi)

/-- The common diagram radix exceeds the number of entries of the
marked filling's trace. -/
theorem marking_trace_radix_bound (D P d C i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] le (traceHeightSum (entry (diagramPolynomials D P d C) i) d d) (succ (diagramDegree D d)) :=
  le_congr (marking_trace_height D P d C i hi).eqSymm (.eqRefl _) (le_succ_self _)

private theorem marked_factor_labels_bound (D P d C i b e k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C) (hk : Γ ⊢[PRAAx] lt k d) :
    let F := entry (diagramPolynomials D P d C) i
    Γ ⊢[PRAAx] labelRange (factorLabels F b d e k) (factorHeight F d k) (diagramLabelCount D) := by
  intro F
  have hj := Common.monus_succ_lt d k hk
  have hi' := hi.shift; have hj' := hj.shift
  have heights := (marked_column_height D P d C i _ hi hj).shift
  unfold labelRange
  refine .allI (.impI ?_)
  simp [Fm.shift, Syn.shift, F] at hi' hj' heights ⊢
  dsimp only [factorLabels]
  exact lt_congr (selected_label_at _ _ _ _ (var 0) Prf.hyp0).eqSymm (.eqRefl _)
    (marked_label_lt_count _ _ _ _ _ _ _ _ hi'.wk hj'.wk
      (lt_congr (.eqRefl _) heights.wk (digit_bound _ _ _ Prf.hyp0))
      (lt_congr (.eqRefl _) heights.wk Prf.hyp0))

/-- All selected labels in every trace of the actual marked filling
lie below the diagram's original label cap. -/
theorem marking_trace_labels_bound (D P d C i b e : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] traceLabelsBound (entry (diagramPolynomials D P d C) i) b d e (diagramLabelCount D) := by
  have hi' := hi.shift
  unfold traceLabelsBound
  refine .allI (.impI ?_)
  simp [Fm.shift, Syn.shift] at hi' ⊢
  exact marked_factor_labels_bound _ _ _ _ _ _ _ (var 0) hi'.wk Prf.hyp0

/-- For an actual compiled marking, the diagram code supplies the
radix bound and the label range used in the row-projection identity. -/
theorem marked_degree_is_projected_row_code (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (support : Γ ⊢[PRAAx] coefficientSupported (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u) :
    let d := columnCount p
    let F := entry (diagramPolynomials D P d C) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] degreeRowProjection b e (diagramLabelCount D) u (exponentRadix p) ≐
      projectedRowCode p w (traceOrdinals F b d e) := by
  intro d F b
  let T := succ (diagramDegree D d)
  have range := marking_trace_labels_bound D P d C i b e hi
  exact supported_degree_is_projected_row_code F R p w u e (diagramLabelCount D) T support layout range
    (marking_trace_radix_bound D P d C i hi)

/-- At the interlacing upper exponent, the retained words found in a
compiled marking choose the last position of each restored row. -/
theorem marked_degree_top_choices (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (support : Γ ⊢[PRAAx] coefficientSupported (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u)
    (atTop : Γ ⊢[PRAAx] degreeRowProjection (diagramRadix D (columnCount p)) e (diagramLabelCount D)
      u (exponentRadix p) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] topChoices p w (traceOrdinals (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e) :=
  supported_degree_top_choices _ R p w u e (diagramLabelCount D) (succ (diagramDegree D (columnCount p)))
    support layout (marking_trace_labels_bound D P (columnCount p) C i _ e hi)
    (marking_trace_radix_bound D P (columnCount p) C i hi) atTop

/-- A coefficient of the actual compiled marking vanishes whenever
its row projection exceeds the interlacing bound. -/
theorem marked_coefficient_above_projection_zero (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u)
    (above : Γ ⊢[PRAAx] lt (upperRowCode p w) (degreeRowProjection (diagramRadix D (columnCount p)) e
      (diagramLabelCount D) u (exponentRadix p))) :
    let d := columnCount p
    let F := entry (diagramPolynomials D P d C) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐ qzero :=
  coefficient_above_row_projection_zero _ R p w u e (diagramLabelCount D) (succ (diagramDegree D (columnCount p)))
    layout (marking_trace_labels_bound D P (columnCount p) C i _ e hi)
    (marking_trace_radix_bound D P (columnCount p) C i hi) above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceDiagram
