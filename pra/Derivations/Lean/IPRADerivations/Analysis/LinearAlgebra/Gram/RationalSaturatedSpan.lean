import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel

/-! # Projecting away a rational family inside a split column block

An integral left inverse on the first block lifts the entire
saturation of the rational family to integral coefficients there. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_right matAdd_congr_matEq
  matAdd_zero_right)
open RationalCommonIndex (frameIndex)
open RationalIntegralBlocks (integerRect integer_mul integer_zero integer_vcat)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq matSub_self)
open RationalMetricPairing (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y G Z T d r s k : PTm n}

theorem saturated_span
    (left : Γ ⊢[PRAAx] matEq (matMul G X r d r) (identityMat r) r r)
    (span : Γ ⊢[PRAAx] matEq (matMul X Z d r k) T d k) :
    let l := rank T d k
    let U := basis T d k
    Γ ⊢[PRAAx] matEq (matMul X (matMul G U r d l) d r l) U d l := by
  intro l U
  let P := matMul X G d r d
  have fix := matEq_trans (matMul_assoc X G X d r d r)
    (matEq_trans (matMul_congr_right X _ _ _ left) (matMul_id_right X d r))
  have same := matEq_trans (matMul_congr_right P _ _ _ (matEq_symm span))
    (matEq_trans (matEq_symm (matMul_assoc P X Z d d r k))
      (matEq_trans (matMul_congr_left Z _ _ _ fix) span))
  have kill := matEq_trans (matMul_sub_left (identityMat d) P T d d k)
    (matEq_trans (matSub_congr_matEq (matMul_id_left T d k) same) (matSub_self T d k))
  have eq := matEq_of_matSub_zero (matEq_trans
    (matEq_symm (matMul_sub_left (identityMat d) P U d d l)) (kill_basis kill))
  exact matEq_trans (matEq_symm (matMul_assoc X G U d r d l))
    (matEq_trans (matEq_symm eq) (matMul_id_left U d l))

theorem project_span_index (il : Γ ⊢[PRAAx] integerRect (hcatMat X Y d r s) d (r+s))
    (ig : Γ ⊢[PRAAx] integerRect G r d)
    (left : Γ ⊢[PRAAx] matEq (matMul G X r d r) (identityMat r) r r)
    (span : Γ ⊢[PRAAx] matEq (matMul X Z d r k) T d k) :
    let L := hcatMat X Y d r s
    Γ ⊢[PRAAx] frameIndex (projectAway L T d (r+s) k) d (r+s) ≐ frameIndex L d (r+s) := by
  let l := rank T d k
  ipra_rcases split_basis (Γ := Γ) (.eqRefl (rank T d k)) as ⟨iu,ir,inv⟩
  have iq := integer_vcat (integer_mul ig iu) (integer_zero s l)
  have lift := matEq_trans (matMul_hcat_vcat X Y (matMul G (basis T d k) r d l)
      (zeroMat s l) d r s l)
    (matEq_trans (matAdd_congr_matEq (saturated_span left span) (matMul_zero_right d s l Y))
      (matAdd_zero_right _ _ _))
  exact (removal_index il iu ir iq inv lift).andE₂

#print axioms saturated_span
#print axioms project_span_index

end LeanProofs.IPRA.Analysis.RationalFrameIndex
