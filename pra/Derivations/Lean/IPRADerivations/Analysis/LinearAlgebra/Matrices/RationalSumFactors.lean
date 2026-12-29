import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Summing row identities with common factors

For each label i, the row Aᵢ F equals W (Bᵢ T). Sum the two varying
families before applying the fixed matrices. Only the first row of
each Aᵢ enters the result. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalInnerInverse (matSum_zero_rect matSum_succ_rect)
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm 2} {F W T k x y r N M i : PTm n}

def sumFactors (A B : PTm 2) (F W T k x y r N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let m := Syn.shift N
    matEq (matMul (inst2 A (var 0) (Syn.shift x)) (Syn.shift F) one (Syn.shift r) m)
      (matMul (Syn.shift W) (matMul (inst2 B (var 0) (Syn.shift y)) (Syn.shift T) m m m)
        one m m) one m)

ipra_subst sumFactors [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2]

theorem sumFactors_at (h : Γ ⊢[PRAAx] sumFactors A B F W T k x y r N) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 A i x) F one r N)
      (matMul W (matMul (inst2 B i y) T N N N) one N N) one N := by
  ipra_elim h at i with [hi] using [sumFactors,subst_matEq,subst_matMul,subst_inst2]

theorem matSum_factors_rect (hm : Γ ⊢[PRAAx] le one M) (hr : Γ ⊢[PRAAx] le r M)
    (h : Γ ⊢[PRAAx] sumFactors A B F W T k x y r N) :
    Γ ⊢[PRAAx] matEq (matMul (matSum A k x M) F one r N)
      (matMul W (matMul (matSum B k y N) T N N N) one N N) one N := by
  ipra_binduct_upto k using [subst_matEq,subst_matMul,subst_matSum]
  · exact ipra_chain matEq_trans with matEq_symm [
      matMul_congr_left F one r N (matSum_zero_rect A x hm hr),
      matMul_zero_left one r N F, ← matMul_zero_right one N N W,
      ← matMul_congr_right W one N N (matMul_zero_left N N N T),
      ← matMul_congr_right W one N N (matMul_congr_left T N N N (matSum_zero B y N))]
  · ipra_step [ih,hi] with [h,hm,hr] using [subst_matEq,subst_matMul,subst_matSum,subst_sumFactors]
    exact ipra_chain matEq_trans with matEq_symm [
      matMul_congr_left _ _ _ _ (matSum_succ_rect A _ _ hm hr),
      matMul_add_left _ _ _ _ _ _, matAdd_congr_matEq ih (sumFactors_at h hi),
      ← matMul_add_right _ _ _ _ _ _,
      ← matMul_congr_right _ _ _ _ (matMul_add_left _ _ _ _ _ _),
      ← matMul_congr_right _ _ _ _ (matMul_congr_left _ _ _ _ (matSum_succ B _ _ _))]

theorem matSum_factors (h : Γ ⊢[PRAAx] sumFactors A B F W T k x y r N) :
    Γ ⊢[PRAAx] matEq (matMul (matSum A k x (one+r)) F one r N)
      (matMul W (matMul (matSum B k y N) T N N N) one N N) one N :=
  matSum_factors_rect (le_add_right one r) (le_add_left r one) h

#print axioms sumFactors_at
#print axioms matSum_factors_rect
#print axioms matSum_factors

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
