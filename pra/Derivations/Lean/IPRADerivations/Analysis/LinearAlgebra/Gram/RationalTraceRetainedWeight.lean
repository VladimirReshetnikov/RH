import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetainedSelf
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightRestriction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRestrictedMinor

/-! # Trace weights of the retained pair

A cut through whole trace blocks determines the number of discarded
blocks. This gives the required splitting of the original weight at
the exact rational widths used by the two lists. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matAdd zeroMat)
open RationalBorderMetric (endBlock pairRows)
open RationalBorderedColumns (restrict_weight subframe)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j k s t h T N J F d p : PTm n}

theorem trace_weight_split (T : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h) :
    Γ ⊢[PRAAx] matEq (blockMetric T s h)
      (blockDiagMat (blockMetric T t h) (blockMetric T (monus s t) h) j k) (j+k) (j+k) := by
  have small : Γ ⊢[PRAAx] le t s := Common.mul_cancel_le hh
    (le_congr (cols.eqTrans (mul_comm _ _)) (width.eqTrans (mul_comm _ _)) (le_add_right j k))
  have sum := eq_add_of_le small
  have tail : Γ ⊢[PRAAx] k ≐ monus s t*h := by
    apply add_left_cancel (a := j)
    refine width.eqTrans (Prf.eqTrans (congrMul sum (.eqRefl _)) ?_)
    ipra_rw [cols]; ipra_ring
  have result := trace_append (Γ := Γ) T t (monus s t) h
  ipra_rw [cols,tail] using [subst_matEq,subst_blockDiagMat]
  ipra_rw [← sum] at result using [subst_matEq,subst_blockMetric]
  exact result

theorem reindex_pairing_weight {r X U : PTm n}
    (width : Γ ⊢[PRAAx] r ≐ s*h)
    (eq : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) X (r+h) (r+h) d) U (r+h) d) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat (blockMetric T s h) (matNeg T h h) r h)
      X (r+h) (r+h) d) U (r+h) d := by
  unfold pairingWeight at eq
  ipra_rw [← width] at eq using [subst_matEq,subst_matMul,subst_blockDiagMat]
  exact eq

theorem retained_trace (x : Coordinates n) (B : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (width : Γ ⊢[PRAAx] j+k ≐ s*h)
    (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (fr : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (row : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h)
      (x.productRows N h (j+k) d) (j+k+h) (j+k+h) d) (pairRows J F d (j+k+h)) (j+k+h) d) :
    let V := retainedFrame F d j k h
    let Y := retainedFrame B d j k h
    let C := scaleMat (natCode N) T h h
    let D := blockDiagMat (blockMetric T t h) (matNeg T h h) j h
    let M := subframe (x.products B N h (j+k) d) j k h
    Γ ⊢[PRAAx] matEq (matAdd (metricGram J V d (j+h)) (endBlock C j h) (j+h) (j+h))
      (zeroMat (j+h) (j+h)) (j+h) (j+h) ⋏
      matEq (pairing J V Y d (j+h)) (matNeg (matMul D M (j+h) (j+h) (j+h)) (j+h) (j+h))
        (j+h) (j+h) := by
  intro V Y C D M
  have full := reindex_pairing_weight width row
  have split := trace_weight_split T hh width cols
  have pull := restrict_weight (matNeg T h h) (x.products B N h (j+k) d) h split
  exact .andI (x.retained_self fr full)
    (matEq_trans (x.retained_pairing B full) (matNeg_congr_matEq pull))

#print axioms trace_weight_split
#print axioms reindex_pairing_weight
#print axioms retained_trace

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
