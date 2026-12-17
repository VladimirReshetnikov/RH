import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableMinor

/-! Recover an exponent vector and its total degree at each nonzero filling or minor coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (substitutedExponent totalDegree labelRange subst_labelRange)
open GaussianRationalHorner (qzero)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open TerminalFillingTraceLabelCounts (traceHeightSum traceCounts trace_count_invariant)
open TerminalFillingMinorSupport (coefficientWord minor_coefficient_word_support)
open TerminalFillingSupportTrace (coefficientSupported trace_addresses_recover_degree)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_address (b N c j : PTm n)
    (hr : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (hj : Γ ⊢[PRAAx] le j (columnDegree c b))
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor c b) (columnDegree c b) j ≐ qzero)) :
    let m := sndT c
    let E := fstT c
    let u := wordCode m (coefficientWord E b m j)
    let A := addresses E b m u m N
    Γ ⊢[PRAAx] substitutedExponent A b N ≐ j ⋏ totalDegree A N ≐ m := by
  intro m E u A
  have h := minor_coefficient_word_support E b m j hj
    (.impI (live.wk.impE ((exponent_inside _ _ _ hj.wk).eqTrans Prf.hyp0)))
  have range : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u m) m N := by
    dsimp only [u,E,m]
    ipra_elim hr at (coefficientWord (fstT c) b (sndT c) j) with [h.andE₁]
      using [retainedLabelRange,subst_labelRange,subst_selectedLabelWord,subst_wordCode]
  have addr := address_info E b m u m N range
  exact .andI (addr.andE₁.eqTrans h.andE₂) addr.andE₂

theorem filling_address (F b r i N : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (live : Γ ⊢[PRAAx] coefficientSupported F b r i) :
    let A := traceCounts F b r i N r
    Γ ⊢[PRAAx] substitutedExponent A b N ≐ i ⋏ totalDegree A N ≐ traceHeightSum F r r := by
  have address := trace_count_invariant F b r i N r
    (trace_labels_bound_of_columns F b r i N labels) (le_refl _)
  exact .andI (address.andE₁.eqTrans (trace_addresses_recover_degree F b r i live)) address.andE₂

#print axioms minor_address
#print axioms filling_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
