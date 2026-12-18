import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot
import IPRADerivations.Foundations.SequenceImageArray

/-! # A gap series depends on its coefficient array only through reductions

The term of a gap series at an edge `i` and an index `j` acts by the reduced
vector of the coefficient `Λ[i][j]` (`gap_edge_at`). So two coefficient arrays
whose entries have the same reduction, for `i < r` and `j < d`, give the same
gap series.

* `gap_row_of_reduced`, `gap_series_of_reduced`: if `Λ₂` is entrywise the
  reduction of `Λ` (`arrayImage projectBody Λ Λ₂ (p, F) r d`), the gap series
  with `Λ` and with `Λ₂` are equal.
* `hom_form_inputs_of_reduced`: the inputs `homFormInputs` of the transport of
  form sums pass from `Λ` to `Λ₂`.

A coefficient table over a quotient packet can therefore be replaced by the
residues of a lift of it, entry by entry, without assuming that its entries
are reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceImageArray (columnImage subst_columnImage arrayImage
  subst_arrayImage column_image_at array_image_column)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- One row of the gap series, for coefficient arrays with the same reductions in column `j`. -/
theorem gap_row_of_reduced (p F R S N A E Λ Λ₂ r j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (col : Γ ⊢[PRAAx] columnImage projectBody Λ Λ₂ (pairT p F) r j) :
    Γ ⊢[PRAAx] gapSeriesRow p F R S N A E Λ r j ≐ gapSeriesRow p F R S N A E Λ₂ r j := by
  unfold gapSeriesRow
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,col] using [subst_gapData,subst_columnImage]
  refine (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  have e := (column_image_at projectBody col hi).eqTrans (project_body _ _ _)
  unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums.scalarVector at e
  rw [← CoordinateCoefficients.coordinate_scale] at e
  have red := (scalar_right_congr _ _ one e).eqTrans (one_scaled _ _ one _ hp)
  unfold gapTerm
  exact jet_act_congr _ _ _ _ _ red.eqSymm (.eqRefl _)

/-- The gap series with a coefficient array and with its entrywise reduction are equal. -/
theorem gap_series_of_reduced (p F R S N A E Λ Λ₂ r d : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (image : Γ ⊢[PRAAx] arrayImage projectBody Λ Λ₂ (pairT p F) r d) :
    Γ ⊢[PRAAx] gapSeries p F R S N A E Λ r d ≐ gapSeries p F R S N A E Λ₂ r d := by
  unfold gapSeries
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,image] using [subst_gapData,subst_arrayImage]
  refine (gap_index_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (gap_index_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact gap_row_of_reduced _ _ _ _ _ _ _ _ _ _ _ hp (array_image_column projectBody image hj)

/-- The inputs of the transport of form sums, for a coefficient array and its entrywise
reduction. -/
theorem hom_form_inputs_of_reduced (φ f : PTm 2)
    (q F p G rI T x d L t M Z E Λ Λ₂ r H y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (image : Γ ⊢[PRAAx] arrayImage projectBody Λ Λ₂ (pairT p G) r d)
    (inputs : Γ ⊢[PRAAx] homFormInputs φ f q F p G rI T x d L t M Z E Λ r H y) :
    Γ ⊢[PRAAx] homFormInputs φ f q F p G rI T x d L t M Z E Λ₂ r H y := by
  unfold homFormInputs at inputs ⊢
  ipra_enter [hh] with [hp,image] using [subst_homFormInput,subst_inst2,subst_arrayImage]
  have inp := inputs.allOpen.wk.impE hh
  unfold homFormInput at inp ⊢
  dsimp only at inp ⊢
  exact .andI inp.andE₁ (.andI inp.andE₂.andE₁ (inp.andE₂.andE₂.eqTrans
    (gap_series_of_reduced _ _ _ _ _ _ _ _ _ _ _ hp image)))

#print axioms gap_series_of_reduced
#print axioms hom_form_inputs_of_reduced

end LeanProofs.IPRA.Algebra.FiniteSeries
