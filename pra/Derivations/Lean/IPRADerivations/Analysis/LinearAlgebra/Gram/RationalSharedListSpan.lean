import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSelection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRank

/-! # Rational span of the common basis and the retracted lists

The first frame lifts the saturated common columns. The two tail
equations recover the original projected lists from the retained ones.
Together these give explicit coordinates in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_right matAdd_congr_matEq
  matAdd_zero_right)
open RationalBorderedColumns (initial tailBlock recoverBlock recover_lists)
open RationalFrameIndex (basis removeColumns kernel_at removal_span
  selectedLift selectedBack saturated_span_at)
open RationalImageIntersection (directSum directSum_integer)
open RationalIntegralBlocks (integerRect integer_identity integer_zero integer_vcat)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B A C A' G h d j k : PTm n}

def listPair (F B d j k : PTm n) :=
  let r := j+k
  matMul (signedLists F B d r) (listSelection j k) d (r+r) (j+j)

theorem integral_selection (j k : PTm n) :
    Γ ⊢[PRAAx] integerRect (listSelection j k) (j+k+(j+k)) (j+j) := by
  have ii : Γ ⊢[PRAAx] integerRect (initial j k) (j+k) j :=
    integer_vcat (integer_identity j) (integer_zero k j)
  exact directSum_integer ii ii

theorem list_span
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (inv : Γ ⊢[PRAAx] matEq (matMul G (signedColumns F d (j+k)) (j+k) d (j+k))
      (identityMat (j+k)) (j+k) (j+k))
    (size : Γ ⊢[PRAAx] rank (sharedTails F B A A' d j k) d (k+k) ≐ k) :
    let r := j+k
    let L := signedLists F B d r
    let T := sharedTails F B A A' d j k
    let U := basis T d (k+k)
    let R := RationalFrameIndex.reader T d (k+k)
    let Q := vcatMat (matMul G U r d k) (zeroMat r k) r r k
    let Z := directSum (recoverBlock A' j k) (recoverBlock A j k) j j r r
    let Y := hcatMat U (removeColumns (listPair F B d j k) U R d (j+j) k) d k (j+j)
    let X := selectedLift L R Q (listSelection j k) d (r+r) k (j+j)
    let H := selectedBack L R Z d (r+r) k (j+j)
    Γ ⊢[PRAAx] matEq (matMul L X d (r+r) (k+(j+j))) Y d (k+(j+j)) ⋏
      matEq (matMul Y H d (k+(j+j)) (r+r)) L d (r+r) := by
  intro r L T U R Q Z Y X H
  have first := saturated_span_at size inv (shared_span A' tail)
  have lift := matEq_trans (matMul_hcat_vcat (signedColumns F d r) (signedColumns B d r)
    (matMul G U r d k) (zeroMat r k) d r r k) (matEq_trans
      (matAdd_congr_matEq first (matMul_zero_right _ _ _ _)) (matAdd_zero_right _ d k))
  have ker := kernel_at size (matEq_refl (matMul (signedLists F B d r)
    (directSum (tailBlock A' j k) (tailBlock A j k) r r k k) d (r+r) (k+k)) d (k+k))
  exact removal_span lift (recover_lists ker)

theorem list_field_width {L Y X H v : PTm n}
    (size : Γ ⊢[PRAAx] j+k+(j+k) ≐ v*h)
    (both : Γ ⊢[PRAAx] matEq (matMul L X d (j+k+(j+k)) (k+(j+j))) Y d (k+(j+j)) ⋏
      matEq (matMul Y H d (k+(j+j)) (j+k+(j+k))) L d (j+k+(j+k))) :
    Γ ⊢[PRAAx] matEq (matMul L X d (v*h) (k+(j+j))) Y d (k+(j+j)) ⋏
      matEq (matMul Y H d (k+(j+j)) (v*h)) L d (v*h) := by
  ipra_rw [← size] using [subst_matEq,subst_matMul]
  exact both

#print axioms list_field_width
#print axioms integral_selection
#print axioms list_span

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
