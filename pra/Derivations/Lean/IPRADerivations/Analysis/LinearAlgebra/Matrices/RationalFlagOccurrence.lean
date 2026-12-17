import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphExchange

/-! # Common columns with specified leading coefficients

At the next block ask for A[U; C] = B[V; D] with C and D prescribed.
The difference of the two leading terms must be in the span of the
two earlier prefixes. The inner inverse computes both corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subMat vcatMat subst_subMat subst_hcatMat)
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockTriangular (matAdd_comm matMul_hcat_vcat subst_matNeg)
open RationalInnerInverse (inImage coordinates subst_inImage)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self matSub_congr_matEq)
open RationalMetricGraph (sub_add_exchange)
open RationalMetricPairing (matEq_of_matSub_zero)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
open private product from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSystem

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d j h m U V : PTm n}

def leading (A C d j h m : PTm n) := matMul (subMat A zero j d h) C d h m

def discrepancy (A B C D d j h m : PTm n) :=
  matSub (leading A C d j h m) (leading B D d j h m) d m

def occurs (A B C D d j h m : PTm n) :=
  inImage (system A B d j j) (discrepancy A B C D d j h m) d (j+j) m

ipra_subst leading [subst_matMul,subst_subMat]
ipra_subst discrepancy [subst_matSub,subst_leading]
ipra_subst occurs [subst_inImage,subst_discrepancy,system,subst_hcatMat,subst_subMat,subst_matNeg]

private theorem difference (A B C D U V d j h m : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matSub (matMul A (vcatMat U C j h m) d (j+h) m)
        (matMul B (vcatMat V D j h m) d (j+h) m) d m)
      (matSub (discrepancy A B C D d j h m)
        (matMul (system A B d j j) (vcatMat V U j j m) d (j+j) m) d m) d m := by
  have split (X Y Z : PTm n) := matEq_trans
    (matMul_congr_left (vcatMat Y Z j h m) d (j+h) m (matEq_hcat_subMat (Γ := Γ) X d j h))
    (matMul_hcat_vcat _ _ Y Z d j h m)
  have left := matEq_trans (split A U C) (matAdd_comm _ _ d m)
  refine matEq_trans (matSub_congr_matEq left (split B V D))
    (matEq_trans (sub_add_exchange _ _ _ _ d m) ?_)
  have prefixB := matMul_congr_left V d j m (matEq_subMat_zero_id (Γ := Γ) B d j)
  exact matSub_congr_matEq (matEq_refl _ _ _) (matEq_trans
    (matSub_congr_matEq prefixB (matEq_refl _ _ _)) (matEq_symm (product A B V U d j m j)))

theorem occurs_of_columns
    (eq : Γ ⊢[PRAAx] matEq (matMul A (vcatMat U C j h m) d (j+h) m)
      (matMul B (vcatMat V D j h m) d (j+h) m) d m) :
    Γ ⊢[PRAAx] occurs A B C D d j h m :=
  RationalInnerInverse.of_factor (matEq_of_matSub_zero (matEq_trans
    (matEq_symm (difference A B C D U V d j h m))
    (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ _ _))))

theorem occurrence_columns (ok : Γ ⊢[PRAAx] occurs A B C D d j h m) :
    let W := coordinates (system A B d j j) (discrepancy A B C D d j h m) d (j+j) m
    let V := matMul (upper j j) W j (j+j) m
    let U := matMul (lower j j) W j (j+j) m
    Γ ⊢[PRAAx] matEq (matMul A (vcatMat U C j h m) d (j+h) m)
      (matMul B (vcatMat V D j h m) d (j+h) m) d m := by
  intro W V U
  have eq := matEq_trans ok (matMul_congr_right _ _ _ _ (split_rows W j j m))
  exact matEq_of_matSub_zero (matEq_trans (difference A B C D U V d j h m)
    (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ _ _)))

theorem solvable_of_occurs (ok : Γ ⊢[PRAAx] occurs A B (identityMat h) D d j h h) :
    Γ ⊢[PRAAx] solvable A B d j h (j+h) :=
  necessary (occurrence_columns ok)

#print axioms occurs_of_columns
#print axioms occurrence_columns
#print axioms solvable_of_occurs

end LeanProofs.IPRA.Analysis.RationalTailSystem
