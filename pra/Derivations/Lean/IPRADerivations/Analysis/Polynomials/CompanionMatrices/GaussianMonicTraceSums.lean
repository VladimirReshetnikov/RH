import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceRationalShift
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceFactors
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalAbelStep

/-! # Reading the two sums in the trace identity

The left sum reads the diagonal for multiplication by XG.
The right sum computes the leading coefficient by
multiplying the top row for G by the column for the remainder
of X F′. Both sums have an independent prefix length. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows (differentRows different_shape)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMatrixTrace (trace)
open GaussianScalarTriangularDeterminant (diagonalBody diagonal_body_at)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicAction (action)
open RationalMonicVandermondeResidual (coefficientRows matrix_specialization_at)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shifted (F G m : PTm n) := embeddedMatrix F (stage F G m zero zero one) m
def lastDiag (F G m j : PTm n) :=
  prev (coefficientRows F m) (coefficientRows G m) m zero zero (embed scalarZero) j
def lead (F G m j : PTm n) :=
  head (coefficientRows F m) (coefficientRows G m) m zero zero (embed scalarZero) j
def coeff (F m j : PTm n) := factor (coefficientRows F m) m (embed scalarZero) j
def dot (F G m j : PTm n) :=
  scalarDot (action F G m) (action F (differentRows F m) m) j (slot m zero) zero

ipra_subst shifted
ipra_subst lastDiag
ipra_subst dot

theorem last_step (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lastDiag F G m (succ j) ≐ qsub (lastDiag F G m j) (qmul (lead F G m j) (coeff F m j)) :=
  (prev_succ _ _ _ _ _ _ j).eqTrans
    (diag_step _ _ _ _ _ _ j hm (embedded_row_shape F m zero) (embedded_row_shape G m zero) hj)

theorem trace_step (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] trace (shifted F G m) (succ j) ≐
      qadd (trace (shifted F G m) j) (lastDiag F G m (succ j)) := by
  refine (GaussianRationalFiniteSum.sum_succ diagonalBody j _).eqTrans (qadd_congr (.eqRefl _) ?_)
  rw [diagonal_body_at]
  exact (rational_shift_diagonal F G m j hm hF hG hj).eqTrans (prev_succ _ _ _ _ _ _ j).eqSymm

theorem dot_step (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] dot F G m (succ j) ≐ qadd (dot F G m j)
      (qmul (lead F G m j) (qnegative (qmul (naturalPoint (monus m j)) (coeff F m j)))) := by
  have u := matrix_specialization_at F G m _ j (.andI hm (.andI hF hG)) (slot_range m zero hm) hj
  have v := matrix_specialization_at F _ m j zero (.andI hm (.andI hF (different_shape F m))) hj hm
  refine (GaussianRationalFiniteSum.sum_succ scalarBody j (scalarData _ _ _ _)).eqTrans (qadd_congr (.eqRefl _) ?_)
  exact (scalar_body_at _ _ _ _ j).eqTrans
    (qmul_congr (u.eqSymm.eqTrans (top_row F G m j hm hF hG hj))
      (v.eqSymm.eqTrans (different_column F m j hm len hF hj)))

#print axioms last_step
#print axioms trace_step
#print axioms dot_step

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
