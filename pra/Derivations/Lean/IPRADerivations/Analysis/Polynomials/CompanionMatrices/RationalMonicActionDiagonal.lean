import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! # Recovering entries of a monic multiplication matrix

In descending order of degree, the companion recurrence gives
A(b+1,j) = A(b,j+1) + F(b) A(0,j). Here A(b,j) is the coefficient
of degree m−1−b in X^j G modulo F. Thus each diagonal can be
reconstructed from the leading coefficients alone. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianMonicCompanionAction (column column_lookup multiplication_matrix_cell
  multiplication_stage_succ scalar_dot)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values monicValues monic_tail values_lookup)
open GaussianPolynomialMultiplicationMatrix (stage slot slot_range slot_complement)
open GaussianRationalHorner (qadd qmul canonical_congr horner_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_tail_value (F m b : PTm n) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] entry (monicValues (matrix F m one) m (embed scalarZero)) (succ b) ≐
      embed (cell F b zero) :=
  (monic_tail (matrix F m one) m (embed scalarZero) b hb).eqTrans
    ((values_lookup _ _ _ _ hb).eqSymm.eqTrans (RationalScalarRows.row_value F m b hb))

private theorem descending_cell (F G m b j : PTm n)
    (hb : Γ ⊢[PRAAx] lt b m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F G m) (slot m b) j ≐
      entry (values (stage (matrix F m one) (matrix G m one) m zero zero j)
        m (embed scalarZero)) b :=
  (multiplication_matrix_cell (matrix F m one) (matrix G m one) m zero zero
    (embed scalarZero) _ j (slot_range m b hb) hj).eqTrans
      (entry_congr (.eqRefl _) (slot_complement m b hb))

theorem diagonal_step (F G m b j : PTm n)
    (hb : Γ ⊢[PRAAx] lt (succ b) m) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let A := action F G m
    Γ ⊢[PRAAx] cell A (slot m b) (succ j) ≐
      qsub (cell A (slot m (succ b)) j)
        (qmul (cell A (slot m zero) j) (embed (cell F b zero))) := by
  let U := matrix F m one
  let V := matrix G m one
  let x := embed (scalarZero : PTm n)
  let R := values (stage U V m zero zero j) m x
  have h : Γ ⊢[PRAAx] lt b m := le_of_lt hb
  have k : Γ ⊢[PRAAx] lt j m := le_of_lt hj
  have hm := le_trans (Common.one_le_succ b) h
  have step := multiplication_stage_succ U V m zero zero j x b hm
    (embedded_row_shape F m zero) (embedded_row_shape G m zero) h
  have shift := (RationalArithmetic.select_one _ GaussianRationalHorner.qzero _
    (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hb))).eqTrans
      (column_lookup R m _ hb)
  refine (descending_cell F G m b _ h hj).eqTrans (step.eqTrans
    ((scalar_dot _ _ _ _ _ hm h).eqTrans (qsub_congr ?_ (qmul_congr ?_ (monic_tail_value F m b h)))))
  · exact shift.eqTrans (descending_cell F G m _ j hb k).eqSymm
  · exact (column_lookup R m zero hm).eqTrans (descending_cell F G m zero j hm k).eqSymm

theorem recover_cell (F G m b j : PTm n)
    (hb : Γ ⊢[PRAAx] lt (succ b) m) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let A := action F G m
    Γ ⊢[PRAAx] cell A (slot m (succ b)) j ≐
      qadd (qmul (cell A (slot m zero) j) (embed (cell F b zero)))
        (cell A (slot m b) (succ j)) := by
  have h := (descending_cell F G m _ j hb (le_of_lt hj)).eqTrans (values_lookup _ _ _ _ hb)
  have hc := canonical_congr h (horner_canonical _ _ _)
  exact (GaussianRationalLinearProduct.add_sub_right _ _ hc).eqSymm.eqTrans
    (qadd_congr (.eqRefl _) (diagonal_step F G m b j hb hj).eqSymm)

#print axioms monic_tail_value
#print axioms diagonal_step
#print axioms recover_cell

end LeanProofs.IPRA.Analysis.RationalMonicAction
