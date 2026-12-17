import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedHalves
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBorderRestriction

/-! # The two selected halves of the original lists

Selection cancels the signs on the isotropic columns. The final
columns pass unchanged, giving exactly the coordinate restriction
used by the subframe minor. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matAdd_congr_matEq
  matAdd_zero_left matEq_hcatMat matNeg_congr_matEq matMul_zero_right)
open RationalBorderMetric (signedHalf firstHalf secondHalf)
open RationalBorderedColumns (initial first_columns hcat_direct extend)
open RationalLocalDefect (matEq_hcat_subMat matEq_subMat_hcat_left)
open RationalLocalExceptional (matMul_neg_right matMul_neg_left)
open RationalMatrixAlgebra
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {W P F X Y d j k h : PTm n}

private theorem take_left (A B d j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B d j k) (initial j k) d (j+k) j) A d j :=
  matEq_trans (first_columns _ d j k) (matEq_subMat_hcat_left A B d j k)

private theorem take_right (A B d j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B d j k) (inclusion j k) d (j+k) k) B d k :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ d j k k)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matMul_id_right _ _ _))
      (matAdd_zero_left _ _ _))

def retainedFrame (F d j k h : PTm n) :=
  matMul F (extend (initial j k) (j+k) j h) d (j+k+h) (j+h)

private theorem select_list
    (left : Γ ⊢[PRAAx] matEq (matMul W X d (j+j) j)
      (matMul (signedColumns F d (j+k)) (initial j k) d (j+k) j) d j)
    (right : Γ ⊢[PRAAx] matEq (matMul P Y d (h+h) h)
      (matMul F (inclusion (j+k) h) d (j+k+h) h) d h) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat W P d (j+j) (h+h)) (signedHalf X Y j h)
      d (j+j+(h+h)) (j+h)) (retainedFrame F d j k h) d (j+h) := by
  let r := j+k
  let A := subMat F zero zero d r
  let B := subMat F zero r d h
  have flip := matEq_trans (matMul_neg_right W X d (j+j) j) (matEq_trans
    (matNeg_congr_matEq (matEq_trans left (matMul_neg_left A (initial j k) d r j))) (matNeg_neg _ d j))
  have split := matEq_hcat_subMat (Γ := Γ) F d r h
  have last := matEq_trans right (matEq_trans (matMul_congr_left _ _ _ _ split)
    (matEq_trans (take_right A B d r h) (matEq_symm (matMul_id_right B d h))))
  have full := matEq_trans (matMul_congr_left _ _ _ _ split)
    (hcat_direct A B (initial j k) (identityMat h) d r h j h)
  exact matEq_trans (hcat_direct W P _ _ d (j+j) (h+h) j h)
    (matEq_trans (matEq_hcatMat flip last) (matEq_symm full))

theorem list_halves (F B d j k h : PTm n) :
    let W := listPair F B d j k
    let P := lastPair F B d (j+k) h
    let Z := hcatMat W P d (j+j) (h+h)
    let m := j+j+(h+h)
    Γ ⊢[PRAAx] matEq (matMul Z (firstHalf j h) d m (j+h))
      (retainedFrame F d j k h) d (j+h) ⋏
      matEq (matMul Z (secondHalf j h) d m (j+h)) (retainedFrame B d j k h) d (j+h) := by
  intro W P Z m
  let r := j+k
  have split := hcat_direct (Γ := Γ) (signedColumns F d r) (signedColumns B d r)
    (initial j k) (initial j k) d r r j j
  have left := matEq_trans (matMul_congr_left (initial j j) d _ _ split) (take_left _ _ d j j)
  have right := matEq_trans (matMul_congr_left (inclusion j j) d _ _ split) (take_right _ _ d j j)
  exact .andI (select_list left (take_left _ _ d h h)) (select_list right (take_right _ _ d h h))

#print axioms list_halves

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
