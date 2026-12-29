import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Reindexing a weighted sum of square matrices

A permutation preserving the weights may match two different families
of matrices, each with its own parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixFamilies (corresponds sum_left)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {w F G P Q : PTm 2} {N c x y z s j : PTm n}

def weightedCorresponds (w F G P : PTm 2) (N c x y z s : PTm n) :=
  let k := inst2 P (var 0) (Syn.shift z)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 w k (Syn.shift c) ≐ inst2 w (var 0) (Syn.shift c)) ⋏
    matEq (inst2 F k (Syn.shift x)) (inst2 G (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s))

ipra_subst weightedCorresponds [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq]

theorem weightedCorresponds_at (h : Γ ⊢[PRAAx] weightedCorresponds w F G P N c x y z s)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] (inst2 w (inst2 P j z) c ≐ inst2 w j c) ⋏
      matEq (inst2 F (inst2 P j z) x) (inst2 G j y) s s := by
  ipra_elim h at j with [hj] using [weightedCorresponds,subst_inst2,subst_matEq]

theorem weighted_reindex (perm : Γ ⊢[PRAAx] permutes P Q N z)
    (h : Γ ⊢[PRAAx] weightedCorresponds w F G P N c x y z s) :
    Γ ⊢[PRAAx] matEq (weighted w F N c x s) (weighted w G N c y s) s s := by
  unfold weighted
  refine matEq_trans (sum_left (U := identityMat s) perm ?_) (matMul_id_left _ _ _)
  unfold corresponds
  ipra_enter [hj] with [h] using [subst_weightedCorresponds,subst_matEq,subst_matMul,
    subst_identityMat,subst_inst2,subst_data]
  ipra_obtain ⟨e,r⟩ := weightedCorresponds_at h hj
  ipra_rw [weighted_at w F _ _ _ _,weighted_at w G _ _ _ _] using [subst_matEq,subst_matMul]
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq e) r) (matEq_symm (matMul_id_left _ _ _))

#print axioms weightedCorresponds_at
#print axioms weighted_reindex

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
