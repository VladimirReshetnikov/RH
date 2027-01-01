import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixTerms
import IPRADerivations.Analysis.Polynomials.Horner.RationalColumnSumError

/-! # Evaluating matrix-vector multiplication in a monic quotient

Compute one polynomial of width m per output row. At an approximate
root, a common precision for the individual products pays for summation
along each row, including when the inner dimension is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual (close)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (table subst_table cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded subst_bounded subst_distanceBounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalConstantEvaluation (value subst_value evaluated subst_evaluated evaluated_at
  sumColumns subst_sumColumns sumColumns_length sumColumns_width sumPrecision subst_sumPrecision
  sumPrecision_positive termsClose sum_error)
open RationalMonicEulerQuotient (original subst_original)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def matrixBody : PTm 3 :=
  let d := sndT (var 2)
  value (cell (fstT (var 2)) (var 0) (var 1)) (fstT d) (sndT d)

def matrixAt (A r k m z : PTm n) := table matrixBody r k (pairT A (pairT m z))

def step (F m A r k H : PTm n) := sumColumns (terms F m A r k H) k r m

def stepDemand (F m A r k H R D : PTm n) := termsDemand F m A r k H R (sumPrecision k D)

ipra_subst matrixAt [subst_table,subst_pairT]
ipra_subst step [subst_sumColumns,subst_terms]
ipra_subst stepDemand [subst_termsDemand,subst_sumPrecision]

theorem matrixAt_cell (A r k m z i p : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] lt p k) :
    Γ ⊢[PRAAx] cell (matrixAt A r k m z) i p ≐ value (cell A i p) m z := by
  ipra_table hi hp [matrixBody,subst_value,subst_cell]

theorem step_length (F m A r k H : PTm n) :
    Γ ⊢[PRAAx] length (step F m A r k H) ≐ r :=
  sumColumns_length _ _ _ _

theorem step_width (F m A r k H i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] length (entry (step F m A r k H) i) ≐ m :=
  sumColumns_width _ _ hm hi

private theorem row_error (F m A r k H R z D U i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i r)
    (hu : Γ ⊢[PRAAx] le (stepDemand F m A r k H R D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U) :
    Γ ⊢[PRAAx] termsClose scalarBody (terms F m A r k H) k m z i
      (scalarData (matrixAt A r k m z) (evaluated H k m z) i zero) (sumPrecision k D) := by
  unfold termsClose
  ipra_enter [hp] with [hm,hd,hi,hu,hz,root] using [subst_distanceBounded,subst_value,
    subst_entry,subst_terms,subst_inst2,subst_scalarData,subst_matrixAt,subst_evaluated,
    subst_sumPrecision,subst_stepDemand,subst_bounded,subst_evaluate,subst_original]
  ipra_scope p _ _ shifting [F,m,A,r,k,H,R,z,D,U,i]
  have e := (scalar_body_at (matrixAt A' r' k' m' z') (evaluated H' k' m' z') i' zero p).eqTrans
    (qmul_congr (matrixAt_cell _ _ _ _ _ _ _ hi hp) (evaluated_at _ _ _ hp))
  exact distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _)
    (precision_at F' m' A' r' k' H' R' z' _ U' i' p hm (sumPrecision_positive k' hd) hi hp hu hz root)

theorem step_error (F m A r k H R z D U : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (stepDemand F m A r k H R D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U) :
    Γ ⊢[PRAAx] close (evaluated (step F m A r k H) r m z)
      (rightMap (matrixAt A r k m z) (evaluated H k m z) r k one) r zero zero one D := by
  unfold close
  ipra_enter [hi] with [hm,hd,hu,hz,root] using [subst_distanceBounded,subst_cell,subst_evaluated,
    subst_step,subst_rightMap,subst_matrixAt,subst_stepDemand,subst_bounded,subst_evaluate,subst_original]
  ipra_scope i _ _ shifting [F,m,A,r,k,H,R,z,D,U]
  exact distance_congr (evaluated_at _ _ _ hi).eqSymm
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_error hm hd hi (row_error F' m' A' r' k' H' R' z' D' U' i hm hd hi hu hz root))

#print axioms subst_matrixAt
#print axioms subst_step
#print axioms subst_stepDemand
#print axioms matrixAt_cell
#print axioms step_length
#print axioms step_width
#print axioms row_error
#print axioms step_error

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
