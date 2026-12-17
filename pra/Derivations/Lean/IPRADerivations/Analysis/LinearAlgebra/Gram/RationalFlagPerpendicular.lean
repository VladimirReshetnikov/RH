import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPerpendicularColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceModelSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive

/-! # The initial columns of a frame are perpendicular to the full frame -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matNeg_congr_matEq matAdd_zero_left)
open RationalBorderMetric (pairRows row_perp)
open RationalCayley (perpendicular)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates trace_symmetric scale_symmetric)
open RationalMetricGraph.Coordinates (chart_symmetric)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric)
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {F J L d p r g h P T N s u : PTm n}

theorem RationalMetricGraph.Coordinates.frame_perpendicular (x : Coordinates n) (N : PTm n)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (sym : Γ ⊢[PRAAx] symmetric J d)
    (rows : Γ ⊢[PRAAx] matEq (matMul L (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) :
    Γ ⊢[PRAAx] perpendicular J F F d r (r+h) := by
  have z := matEq_eq_matNeg_of_matAdd_zero (matAdd_zero_left (Γ := Γ) (zeroMat (r+h) r) (r+h) r)
  have unsigned := matEq_trans (matNeg_neg (Γ := Γ) _ d r) (matEq_subMat_zero_id F d r)
  apply row_perp sym rows
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm unsigned)) ?_
  exact matEq_trans (matMul_neg_right _ _ _ _ _)
    (matEq_trans (matNeg_congr_matEq (x.kill_signed N fr)) (matEq_symm z))

namespace RationalIntegralPlane

theorem lattice_flag (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let J := traceForm T (lattice N g s h) u h
    let F := inclusions (g*h) h (s*h)
    Γ ⊢[PRAAx] symmetric J (u*h) ⋏ perpendicular J F F (u*h) (s*h) (s*h+h) := by
  intro J F
  have sym := chart_symmetric (trace_symmetric g st) (scale_symmetric _ st)
    (lattice_chart pos size st hn norm)
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have width : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [size]; ipra_ring
  exact .andI sym ((coordinates P N g s h).frame_perpendicular N
    (inclusion_frame P N width dim) sym (lattice_frame_rows pos size st hn norm))

#print axioms Coordinates.frame_perpendicular
#print axioms lattice_flag

end RationalIntegralPlane
end LeanProofs.IPRA.Analysis
