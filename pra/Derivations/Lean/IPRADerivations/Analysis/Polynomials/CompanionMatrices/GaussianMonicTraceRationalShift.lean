import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceShift
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual

/-! # Reading the shifted rational multiplication matrix

Embedding the rational orbit at a chosen stage and restarting the
Gaussian orbit there gives the same evaluated entries as restarting
from the corresponding stage of the original Gaussian orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMonicCompanion
  (rowShape row_shape_at subst_rowShape values values_congr values_lookup subst_values)
open GaussianPolynomialMultiplicationMatrix
  (bound stage stage_zero normalized_values_entry matrix slot slot_range)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarDeterminant (evaluatedTable)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates literal_stage_from_coordinates)
open GaussianMonicShiftedOrbit (weighted)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open RationalBivariateGaussianEmbedding (embedded_row_shape row_evaluation)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows matrix_specialization_at)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded subst_rowsEmbedded row_embedded_at)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding
  (targetStage stage_profile paired_rows_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem initial_value (F G m x r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (values (stage F G m zero zero zero) m x) r ≐ entry (values G m x) r :=
  (entry_congr (values_congr (stage_zero F G m zero zero) (.eqRefl _) (.eqRefl _)) (.eqRefl _)).eqTrans
    (normalized_values_entry G m r x hr)

private theorem embedded_initial (F P Q m r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hP : Γ ⊢[PRAAx] rowShape P m zero) (hQ : Γ ⊢[PRAAx] rowShape Q m zero)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m zero) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (values (stage F (coefficientRows P m) m zero zero zero) m (embed scalarZero)) r ≐
      cell (weighted F m zero (embed scalarZero) m zero (values Q m (embed scalarZero))) r zero := by
  let x : PTm n := embed scalarZero
  refine (initial_value F _ m x r hr).eqTrans ((values_lookup _ _ _ _ hr).eqTrans ?_)
  refine (row_evaluation P m zero scalarZero r hP hr).eqSymm.eqTrans ?_
  have t := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport (entry P r) (entry Q r)
    one scalarZero (row_shape_at _ _ _ _ hP hr) (row_shape_at _ _ _ _ hQ hr)
      (row_embedded_at _ _ _ _ _ hE hr)
  exact t.eqTrans ((values_lookup Q m x r hr).eqSymm.eqTrans
    ((initial_value F Q m x r hr).eqSymm.eqTrans
      (literal_stage_coordinates F Q m zero zero x zero r hm hF hQ hr)))

theorem embedded_stage (F P Q m r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hP : Γ ⊢[PRAAx] rowShape P m zero) (hQ : Γ ⊢[PRAAx] rowShape Q m zero)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m zero) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] entry (values (stage (coefficientRows F m) (coefficientRows P m)
        m zero zero j) m (embed scalarZero)) r ≐
      entry (values (stage (coefficientRows F m) Q m zero zero j) m (embed scalarZero)) r := by
  let U := coefficientRows F m
  let x : PTm n := embed scalarZero
  have hU : Γ ⊢[PRAAx] rowShape U m zero := embedded_row_shape F m zero
  refine .eqTrans ?_ (literal_stage_coordinates U Q m zero zero x j _ hm hU hQ hr).eqSymm
  refine literal_stage_from_coordinates U (coefficientRows P m) m zero zero x m (values Q m x)
    j _ hm hU (embedded_row_shape P m zero) ?_ hr
  ipra_enter [hin] with [hm, hU, hP, hQ, hE] using [U, x, subst_rowShape, subst_rowsEmbedded,
    subst_values, subst_coefficientRows, subst_embed, subst_scalarZero, PTm.subst_zero]
  exact embedded_initial _ _ _ _ (var 0) hm hU hP hQ hE hin

theorem embedded_cell (F P Q m r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hP : Γ ⊢[PRAAx] rowShape P m zero) (hQ : Γ ⊢[PRAAx] rowShape Q m zero)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m zero) (hr : Γ ⊢[PRAAx] lt r m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F P m) r j ≐
      cell (evaluatedTable (matrix (coefficientRows F m) Q m zero zero) m (embed scalarZero)) r j := by
  let U := coefficientRows F m
  let x : PTm n := embed scalarZero
  refine (matrix_specialization_at F P m r j (.andI hm (.andI hF hP)) hr hj).eqTrans ?_
  refine (multiplication_matrix_cell U (coefficientRows P m) m zero zero x r j hr hj).eqTrans ?_
  refine .eqTrans ?_ (multiplication_matrix_cell U Q m zero zero x r j hr hj).eqSymm
  exact embedded_stage F P Q m _ j hm hP hQ hE (slot_range m r hr)

theorem stage_pair (F G m s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    let H := RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero s
    let Q := targetStage F G m zero zero s
    Γ ⊢[PRAAx] rowShape H m zero ⋏ rowShape Q m zero ⋏ rowsEmbedded H Q m zero := by
  intro H Q
  have width : Γ ⊢[PRAAx] bound zero zero s ≐ zero := by unfold bound; ipra_ring
  have hp := paired_rows_congr (.eqRefl _) (.eqRefl _) width (stage_profile F G m zero zero s hm hF hG)
  have hq := GaussianPolynomialMultiplicationMatrix.stored_congr (.eqRefl _) (.eqRefl _) width
    (GaussianPolynomialMultiplicationMatrix.stage_stored (coefficientRows F m) (coefficientRows G m)
      m zero zero s (embedded_row_shape G m zero))
  exact .andI hp.andE₁ (.andI hq.andE₂.andE₁ hp.andE₂)

theorem rational_shift_cell (F G m s r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] lt r m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F
      (RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero s) m) r j ≐
      cell (evaluatedTable (matrix (coefficientRows F m) (targetStage F G m zero zero s)
        m zero zero) m (embed scalarZero)) r j := by
  have h := stage_pair F G m s hm hF hG
  exact embedded_cell F _ _ m r j hm hF h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hr hj

theorem rational_shift_diagonal (F G m j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F
      (RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage F G m zero zero one) m) j j ≐
      entry (values (stage (coefficientRows F m) (coefficientRows G m) m zero zero (succ j))
        m (embed scalarZero)) (slot m j) :=
  (rational_shift_cell F G m one j j hm hF hG hj hj).eqTrans
    (shift_diagonal (coefficientRows F m) (coefficientRows G m) m (embed scalarZero) j hm
      (embedded_row_shape F m zero) (embedded_row_shape G m zero) hj)

#print axioms embedded_stage
#print axioms embedded_cell
#print axioms stage_pair
#print axioms rational_shift_cell
#print axioms rational_shift_diagonal

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
