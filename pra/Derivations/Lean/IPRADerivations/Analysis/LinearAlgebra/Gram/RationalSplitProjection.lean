import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitExtension

/-! # Recovering the generators before a split projection

Retain the removed coordinates as the first rows and take saturated
kernel coordinates of the projected family as the remaining rows.
The resulting map splits if the removed columns have integral lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_right matMul_hcat_vcat matAdd_congr_matEq
  matAdd_comm matEq_hcatMat)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_vcat integer_add integer_neg)
open RationalIntegralProjection (rank sectionOf selected readMap read)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq matSub_self matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L U R Q d m l : PTm n}

def joinedMap (L U R d m l : PTm n) :=
  let P := removeColumns L U R d m l
  vcatMat (matMul R L l d m) (RationalIntegralProjection.map P d m) l (rank P d m) m

def joinedSection (L U R Q d m l : PTm n) :=
  let P := removeColumns L U R d m l
  let a := rank P d m
  hcatMat Q (removeColumns (sectionOf P d m) Q (matMul R L l d m) m a l) m l a

theorem joined_split
    (left : Γ ⊢[PRAAx] matEq (matMul R U l d l) (identityMat l) l l)
    (lift : Γ ⊢[PRAAx] matEq (matMul L Q d m l) U d l) :
    let a := rank (removeColumns L U R d m l) d m
    Γ ⊢[PRAAx] matEq (matMul (joinedMap L U R d m l) (joinedSection L U R Q d m l)
      (l+a) m (l+a)) (identityMat (l+a)) (l+a) (l+a) := by
  intro a
  let P := removeColumns L U R d m l
  let X := matMul R L l d m
  have inv := matEq_trans (matMul_assoc R L Q l d m l)
    (matEq_trans (matMul_congr_right R _ _ _ lift) left)
  have back := matEq_trans (matMul_assoc U X Q d l m l)
    (matEq_trans (matMul_congr_right U _ _ _ inv) (matMul_id_right U d l))
  have kill := matEq_trans (matMul_sub_left L (matMul U X d l m) Q d m l)
    (matEq_trans (matSub_congr_matEq lift back) (matSub_self U d l))
  refine join_section inv ?_ (selected P d m).andE₂.andE₂.andE₁
  exact matEq_trans (matMul_congr_left Q _ _ _ (matEq_symm (read P d m)))
    (matEq_trans (matMul_assoc (readMap P d m) P Q a d m l)
      (matEq_trans (matMul_congr_right _ _ _ _ kill) (matMul_zero_right _ _ _ _)))

theorem joined_recover (L U R d m l : PTm n) :
    let P := removeColumns L U R d m l
    let a := rank P d m
    Γ ⊢[PRAAx] matEq (matMul (hcatMat U (frame P d m) d l a)
      (joinedMap L U R d m l) d (l+a) m) L d m := by
  intro P a
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ d l a m) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ d m) (selected P d m).andE₂.andE₂.andE₂)
    (matEq_trans (matAdd_comm _ _ d m) (matAdd_sub_cancel _ _ d m))

#print axioms joined_split
#print axioms joined_recover

end LeanProofs.IPRA.Analysis.RationalFrameIndex
