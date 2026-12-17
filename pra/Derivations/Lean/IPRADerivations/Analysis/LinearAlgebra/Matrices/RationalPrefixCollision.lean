import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixKernel

/-! # The first joint kernel gives a nontrivial leading pair

If the shorter prefixes are independent, a relation supported on
them is zero. A nonzero kernel projection after adding one block
therefore yields common columns with a nonzero coefficient on at
least one side. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockTriangular (zeroMat matEq_vcatMat matAdd_congr_matEq matAdd_zero_right matMul_zero_right)
open RationalBorderPairing (vcat_zero)
open RationalBorderedColumns (split_input)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P X Y C D d j h m : PTm n}

private theorem drop_zero (A X : PTm n)
    (nil : Γ ⊢[PRAAx] matEq C (zeroMat h m) h m) :
    Γ ⊢[PRAAx] matEq (matMul A (vcatMat X C j h m) d (j+h) m) (matMul A X d j m) d m := by
  have front := matMul_congr_left X d j m (matEq_subMat_zero_id (Γ := Γ) A d j)
  have last := matEq_trans (matMul_congr_right (subMat A zero j d h) d h m nil)
    (matMul_zero_right _ _ _ _)
  exact matEq_trans (split_input A X C d j h m)
    (matEq_trans (matAdd_congr_matEq front last) (matAdd_zero_right _ _ _))

theorem zero_of_prefix (sep : Γ ⊢[PRAAx] independent A B d j)
    (common : Γ ⊢[PRAAx] matEq (matMul A (vcatMat X C j h m) d (j+h) m)
      (matMul B (vcatMat Y D j h m) d (j+h) m) d m)
    (nil : Γ ⊢[PRAAx] matEq C (zeroMat h m) h m ⋏ matEq D (zeroMat h m) h m) :
    Γ ⊢[PRAAx] matEq X (zeroMat j m) j m ⋏ matEq Y (zeroMat j m) j m :=
  zero_of_independent sep (matEq_trans (matEq_symm (drop_zero A X nil.andE₁))
    (matEq_trans common (drop_zero B Y nil.andE₂)))

def firstRows (P w m : PTm n) := subMat P zero zero w m
def secondRows (P w m : PTm n) := subMat P w zero w m
def newRows (P j h m : PTm n) := subMat P j zero h m

theorem prefix_collision (sep : Γ ⊢[PRAAx] independent A B d j) :
    let w := j+h
    let X := firstRows P w m
    let Y := secondRows P w m
    let C := newRows X j h m
    let D := newRows Y j h m
    (Γ ⊢[PRAAx] matEq (matMul (system B A d w w) P d (w+w) m) (zeroMat d m) d m) →
    (Γ ⊢[PRAAx] neg (matEq P (zeroMat (w+w) m) (w+w) m)) →
    (Γ ⊢[PRAAx] occurs A B C D d j h m ⋏
      neg (matEq C (zeroMat h m) h m ⋏ matEq D (zeroMat h m) h m)) := by
  intro w X Y C D ker nz
  have left := matEq_vcat_subMat (Γ := Γ) X j h m
  have right := matEq_vcat_subMat (Γ := Γ) Y j h m
  have eq := matEq_trans (matEq_symm (matMul_congr_right A d w m left))
    (matEq_trans (common_of_kernel ker) (matMul_congr_right B d w m right))
  refine .andI (occurs_of_columns eq) ?_
  ipra_enter [nil] with [sep,eq,left,right,nz]
  have old := zero_of_prefix sep eq nil
  have x := matEq_trans left (matEq_trans (matEq_vcatMat old.andE₁ nil.andE₁) (vcat_zero _ _ _))
  have y := matEq_trans right (matEq_trans (matEq_vcatMat old.andE₂ nil.andE₂) (vcat_zero _ _ _))
  exact nz.impE (matEq_trans (matEq_vcat_subMat P w w m)
    (matEq_trans (matEq_vcatMat x y) (vcat_zero _ _ _)))

#print axioms zero_of_prefix
#print axioms prefix_collision

end LeanProofs.IPRA.Analysis.RationalTailSystem
