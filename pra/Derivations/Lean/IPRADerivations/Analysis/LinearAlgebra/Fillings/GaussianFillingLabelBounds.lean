import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingTraceLabelCounts
import IPRADerivations.Analysis.Polynomials.Determinants.ColumnLabelBounds

/-! # Label and degree bounds for filling polynomials

A uniform bound on every label in a filling applies to each retained
permutation and to every trace of its coefficient convolution.
The total height bounds the degree of each individual column. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count digit_bound)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange columns_label_range_at)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalFillingPolynomialMinor (polynomialMinor horizon selectedLabelWord subst_selectedLabelWord
  selected_label_at)
open TerminalFillingTraceLabelCounts (traceLabelsBound factorLabels traceHeightSum full_trace_height_sum
  forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourceCoefficientReductionPivotPrefix

/-- The coefficient buffer of the minor of a filling column, at its computed horizon. -/
def columnMinor (c b : PTm n) : PTm n := polynomialMinor (fstT c) b (sndT c) (horizon (fstT c) b (sndT c))

/-- The degree bound of the coefficient buffer of a filling column. -/
def columnDegree (c b : PTm n) : PTm n := sndT c * horizon (fstT c) b (sndT c)

/-- The coefficient of degree `x` of the minor of a filling column. -/
def columnCoefficient (c b x : PTm n) : PTm n := exponentCoefficient (columnMinor c b) (columnDegree c b) x

ipra_subst columnMinor
ipra_subst columnDegree
ipra_subst columnCoefficient

#print axioms subst_columnMinor
#print axioms subst_columnDegree
#print axioms subst_columnCoefficient

end SourceCoefficientReductionPivotPrefix

namespace TerminalBorderingCofactorCoefficient

/-- All selected labels in any retained word fit within the common
variable-label bound. -/
def retainedLabelRange (E m N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (count (Syn.shift m)) ⟶ labelRange
    (selectedLabelWord (Syn.shift E) (Syn.shift m) (wordCode (Syn.shift m) (var 0)) (Syn.shift m))
      (Syn.shift m) (Syn.shift N))

ipra_subst retainedLabelRange [Syn.subst_shift, Syn.shift_subst, subst_count, subst_lt, subst_labelRange,
  subst_selectedLabelWord, subst_wordCode]

#print axioms subst_retainedLabelRange

end TerminalBorderingCofactorCoefficient

namespace SourceCoefficientReductionPivotDigits

/-- If all cells of the label matrices of the first `d` columns of a filling are below `N`, the
labels of every trace of the prefix are below `N`. -/
theorem trace_labels_bound_of_columns (F b d e N : PTm n) (h : Γ ⊢[PRAAx] columnsLabelRange F d N) :
    Γ ⊢[PRAAx] traceLabelsBound F b d e N := by
  unfold traceLabelsBound labelRange
  ipra_enter [hk, hi] with [h]
  dsimp only [factorLabels]
  exact lt_congr (selected_label_at _ _ _ _ (var 0) hi).eqSymm (.eqRefl _)
    (columns_label_range_at _ _ _ _ _ (var 0) h (Common.monus_succ_lt _ _ hk) (digit_bound _ _ _ hi) hi)

#print axioms trace_labels_bound_of_columns

end SourceCoefficientReductionPivotDigits

namespace TerminalNullFrame

open TerminalBorderingCofactorCoefficient (retainedLabelRange)

theorem filling_column_labels (A d N i : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A d N) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] retainedLabelRange (fstT (entry A i)) (sndT (entry A i)) N := by
  unfold retainedLabelRange labelRange
  ipra_enter [_hs,hk] with [labels,hi] using [subst_columnsLabelRange,subst_entry,subst_wordCode,
    subst_count,subst_selectedLabelWord]
  exact lt_congr (selected_label_at _ _ _ _ (var 0) hk).eqSymm (.eqRefl _)
    (columns_label_range_at _ _ _ _ _ (var 0) labels hi (digit_bound _ _ _ hk) hk)

theorem filling_column_height (A d T i : PTm n)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (sndT (entry A i)) T := by
  have total := le_congr (full_trace_height_sum A d) (.eqRefl _) radix
  have term := sum_term_le forwardHeightBody (x := A) hi
  simpa only [forwardHeightBody,inst2,subst_entry,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using le_trans term total

#print axioms filling_column_labels
#print axioms filling_column_height

end TerminalNullFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
