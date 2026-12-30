import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceDiagonal
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceEuler
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual

/-! # The top power and the constant input of the monic action

Matrix indices refer to ascending powers. The row for the top power
reads the leading coefficient at successive companion stages. The
column for the constant input recovers the original coefficients in
reverse order, including those of the reduced Euler derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape values_congr)
open GaussianPolynomialMultiplicationMatrix
  (stage_zero slot slot_range slot_complement normalized_values_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalNaturalScale (naturalPoint)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows matrix_specialization_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge (rowList)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows
  (differentRows different_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem top_row (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F G m) (slot m zero) j ≐
      head (coefficientRows F m) (coefficientRows G m) m zero zero (embed scalarZero) j := by
  have ht := slot_range m zero hm
  exact (matrix_specialization_at F G m _ j (.andI hm (.andI hF hG)) ht hj).eqTrans
    ((multiplication_matrix_cell (coefficientRows F m) (coefficientRows G m) m zero zero
      (embed scalarZero) _ j ht hj).eqTrans (entry_congr (.eqRefl _) (slot_complement m zero hm)))

theorem first_column (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F G m) j zero ≐ entry (rowList G m) (slot m j) := by
  let A := coefficientRows F m
  let B := coefficientRows G m
  let x := embed (scalarZero : PTm n)
  have e := values_congr (stage_zero A B m zero zero (Γ := Γ)) (.eqRefl m) (.eqRefl x)
  exact (matrix_specialization_at F G m j zero (.andI hm (.andI hF hG)) hj hm).eqTrans
    ((multiplication_matrix_cell A B m zero zero x j zero hj hm).eqTrans
      ((entry_congr e (.eqRefl _)).eqTrans (normalized_values_entry B m _ x (slot_range m j hj))))

theorem different_column (F m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F (differentRows F m) m) j zero ≐
      qnegative (qmul (naturalPoint (monus m j)) (factor (coefficientRows F m) m (embed scalarZero) j)) :=
  (first_column F _ m j hm hF (different_shape F m) hj).eqTrans (different_entry F m j hm len hF hj)

#print axioms top_row
#print axioms first_column
#print axioms different_column

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
