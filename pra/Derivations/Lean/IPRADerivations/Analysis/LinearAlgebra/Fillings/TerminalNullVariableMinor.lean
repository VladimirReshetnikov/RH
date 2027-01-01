import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableGrid

/-! Interchange the exponent and permutation sums to evaluate a minor at arbitrary variables. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord term_address_bound
  horizon subst_horizon horizon_covers computed_minor_coefficient_at_degree)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalFubini (column rowFirst row_sum_at column_sum_at)
open GaussianScalarDeterminant (scalar_leibniz)
open MinorSubst (evaluation subst_evaluation)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_rows (w b N E m : PTm n) :
    let d := m*horizon E b m
    Γ ⊢[PRAAx] value w b N (TerminalFillingPolynomialMinor.polynomialMinor E b m (horizon E b m)) d ≐
      rowFirst signedGrid (succ d) (count m) (signedData w b N E m) := by
  intro d
  dsimp only [d]
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] using [subst_pairT,subst_point,subst_signedData,subst_count,subst_horizon,
    TerminalFillingPolynomialMinor.subst_polynomialMinor]
  rw [← GaussianRationalFubini.row_sum_body_at]
  have lower := Common.le_of_lt_succ he
  refine (term_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) ((exponent_inside _ _ _ lower).eqTrans
    (computed_minor_coefficient_at_degree _ _ _ _ lower))).eqTrans (signed_row _ _ _ _ _ _).eqSymm

theorem minor_term (w T N E m t : PTm n)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hm : Γ ⊢[PRAAx] le m T) (ht : Γ ⊢[PRAAx] lt t (count m)) :
    let b := succ T
    Γ ⊢[PRAAx] column signedGrid t (succ (m*horizon E b m)) (signedData w b N E m) ≐
      GaussianScalarDeterminant.signedTerm (evaluation w E m) m t := by
  intro b
  have h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m t) m) m N := by
    ipra_elim bounds at t with [ht] using [retainedLabelRange,subst_labelRange,
      subst_selectedLabelWord,subst_wordCode]
  have hd := term_address_bound (Γ := Γ) E b m _ (wordCode m t) m (horizon_covers _ _ _) (le_refl _)
  exact (signed_column _ _ _ _ _ _ _ (Order.lt_succ_of_le hd)).eqTrans
    (qmul_congr (.eqRefl _) (raw_product w T N E m _ h hm).eqSymm)

theorem minor_value (w T N c : PTm n)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (hm : Γ ⊢[PRAAx] le (sndT c) T) :
    Γ ⊢[PRAAx] value w (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T)) ≐
      MinorSubst.columnValue w c := by
  refine (minor_rows _ _ _ _ _).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (scalar_leibniz _ _).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [bounds,hm] using [subst_retainedLabelRange,subst_horizon,subst_signedData,
    subst_pairT,subst_evaluation]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (column_sum_at _ _ _ _).eqTrans ((minor_term _ _ _ _ _ _ bounds hm ht).eqTrans
    (GaussianScalarDeterminant.signed_body_at _ _ _).eqSymm)

#print axioms minor_rows
#print axioms minor_term
#print axioms minor_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
