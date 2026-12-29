import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumFactors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantWeight

/-! # Weighted matrix identities from counts grouped by label

Each label contributes H natural count rows. Each row may have
its own positive mass. On its support F is the shifted row
divided by this mass. Consequently the sum acts on F with
weight H at every label, including when H is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAverages (weighted constantWeights weighted_constant)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalRowSampling (ones subst_ones)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A V f d y c : PTm 2}
  {F W T k x u z H r N w E : PTm n}

def normalizedFactors (A V f d y : PTm 2) (F W T k x u z H r N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let p := inst2 y (var 0) (Syn.shift z)
    let m := Syn.shift N
    let h := Syn.shift H
    let b := Syn.shift r
    let U := matMul (Syn.shift W)
      (matMul (inst2 V (var 0) (Syn.shift u)) (Syn.shift T) m m m) one m m
    matEq (inst2 A (var 0) (Syn.shift x))
      (matMul (ones h) (naturalRows f d h b p) one h b) one b ⋏
    normalizedOnRows f d (Syn.shift F) U h b m p)

ipra_subst normalizedFactors [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_normalizedOnRows,
  subst_matEq,subst_matMul,subst_ones,subst_naturalRows]

theorem normalizedFactors.factors
    (h : Γ ⊢[PRAAx] normalizedFactors A V f d y F W T k x u z H r N) :
    Γ ⊢[PRAAx] sumFactors A V F (scaleMat (natCode H) W one N) T k x u r N := by
  unfold sumFactors
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_scaleMat,subst_natCode,subst_inst2]
  ipra_obtain ⟨row,values⟩ := h.allOpen.wk.impE hi
  exact ipra_chain matEq_trans with matEq_symm [
    matMul_congr_left _ _ _ _ row, naturalRows_normalized_total values,
    ← scaleMat_mul_right _ _ _ _ _ _]

theorem normalizedFactors.weighted_mul
    (h : Γ ⊢[PRAAx] normalizedFactors A V f d y F W T k x u z H r N)
    (wt : Γ ⊢[PRAAx] constantWeights c k w (natCode H))
    (row : Γ ⊢[PRAAx] matEq E (matSum A k x (one+r)) one r) :
    Γ ⊢[PRAAx] matEq (matMul E F one r N)
      (matMul W (matMul (weighted c V k w u N) T N N N) one N N) one N := by
  exact ipra_chain matEq_trans with matEq_symm [
    matMul_congr_left _ _ _ _ row, matSum_factors (normalizedFactors.factors h),
    scaleMat_mul_right _ _ _ _ _ _,
    ← scaleMat_mul_left _ _ _ _ _ _,
    ← matMul_congr_right _ _ _ _ (scaleMat_mul_right _ _ _ _ _ _),
    ← matMul_congr_right _ _ _ _ (matMul_congr_left _ _ _ _ (weighted_constant V u N wt))]

#print axioms normalizedFactors.factors
#print axioms normalizedFactors.weighted_mul

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
