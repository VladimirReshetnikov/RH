import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDifference

/-! # Transport the target evaluation to a common basis -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily}
variable {T N x y a c p d : PTm n}

namespace Motion

open RationalColumnList (subst_pack)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_congr_matEq)

def common (C : Motion) (x y : PTm n) :=
  inst1 C.targetMap y ≐ inst1 C.targetMap x ⋏ inst1 C.level y ≐ inst1 C.level x

ipra_subst common [subst_inst1]

theorem transport (self : Γ ⊢[PRAAx] C.realizes W N y y)
    (data : Γ ⊢[PRAAx] C.common x y) (basis : Γ ⊢[PRAAx] W.sameInput x y)
    (rows : Γ ⊢[PRAAx] inst1 C.rows y ≐ inst1 C.rows x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (deg : Γ ⊢[PRAAx] inst1 C.degree y ≐ inst1 C.degree x)
    (width : Γ ⊢[PRAAx] inst1 C.width y ≐ inst1 C.width x)
    (con : Γ ⊢[PRAAx] matEq (inst1 C.constraint x) (inst1 C.constraint y)
      (inst1 C.rows x) (inst1 C.dimension x))
    (low : Γ ⊢[PRAAx] matEq (inst1 C.lower x) (inst1 C.lower y)
      (N*inst1 C.degree x) (inst1 C.width x)) :
    Γ ⊢[PRAAx] C.realizes W N x y := by
  simp only [realizes,expandedTarget,GramFamily.target,scaled] at self
  ipra_rw [data.andE₁,data.andE₂,rows,dim,deg,width,← basis.andE₂.andE₂.andE₂] at self using
    [subst_inst1,subst_matEq,subst_matMul,subst_scaleMat,subst_natCode,subst_extend,subst_pack]
  refine matEq_trans (matMul_congr_left _ _ _ _ con) (matEq_trans self ?_)
  exact matMul_congr_right _ _ _ _ (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm low))

#print axioms transport

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
