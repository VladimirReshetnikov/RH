import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonKernel

/-! # The field image underlying a projected cut -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat isBlockAlgMat_matMul)
open RationalMatrixAlgebra
open RationalSelectedTests (forms)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V O J t τ M N f T k w h u : PTm n}

def fieldMap (x : Side n) (H U V O k w h u : PTm n) :=
  matMul O (Cut.commonMap U V (forms H x.tests (k*h) (w*h)) k w h) (u*h) (k*h) (k*h)

theorem common_field (x : Side n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (ho : Γ ⊢[PRAAx] isBlockAlgMat E a u k h O)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a w k h (forms H x.tests (k*h) (w*h)))
    (sp : Γ ⊢[PRAAx] symmetric P (k*h)) (pp : Γ ⊢[PRAAx] positivePivots P (k*h))
    (data : Γ ⊢[PRAAx] x.valid P H U V J O (k*h) (u*h) t (w*h) τ T M N f) :
    let b := k*h
    let j := u*h
    let Z := Cut.commonMap U V (forms H x.tests b (w*h)) k w h
    let A := x.fieldMap H U V O k w h u
    let L := x.cut.commonCoords Z b x.tail b
    Γ ⊢[PRAAx] isBlockAlgMat E a u k h A ⋏
      matEq (matMul A x.cut.common j b x.cut.p) x.columns j x.cut.p ⋏
      matEq (matMul x.columns L j x.cut.p b) A j b := by
  intro b j Z A L
  have cols := data.andE₂.andE₂.andE₂.andE₁
  have ker := x.cut.common_kernel field hu hv hg sp pp data.andE₁ data.andE₂.andE₁
  refine .andI (isBlockAlgMat_matMul (isRatField_comm field).andE₁ ho ker.andE₁) (.andI ?_ ?_)
  · exact matEq_trans (matMul_assoc O Z x.cut.common j b b x.cut.p)
      (matEq_trans (matMul_congr_right O j b x.cut.p ker.andE₂.andE₁) (matEq_symm cols))
  exact matEq_trans (matMul_congr_left L j x.cut.p b cols)
    (matEq_trans (matMul_assoc O x.cut.common L j b x.cut.p b)
      (matMul_congr_right O j b b ker.andE₂.andE₂))

#print axioms common_field

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
