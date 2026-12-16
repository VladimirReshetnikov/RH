import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFiberMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedDifference

/-! # The scalar divides the projected difference of the moved frames

Both middle blocks have the same projection as the chosen reference.
The packed differences therefore lie in the kernel. Applying the
residue calculation there gives an integral matrix of multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (GramFamily shiftLift subst_shiftLift)
open RationalLocalInversion (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : GramFamily} {x y N : PTm n}
open RationalBlockRank (KernelFamily)
open RationalColumnList (pack subst_pack)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

namespace Motion

variable {C : Motion} {F : KernelFamily} {a T : PTm n}

theorem in_kernel (rx : Γ ⊢[PRAAx] C.read W F T N x a)
    (mx : Γ ⊢[PRAAx] C.moved W N x a) :
    Γ ⊢[PRAAx] F.vanishes N x :=
  RationalProjectedDifference.vanishes rx.andE₂.andE₂.andE₁ rx.andE₂.andE₂.andE₂ (projected rx mx)

theorem divide (rx : Γ ⊢[PRAAx] C.read W F T N x a)
    (ry : Γ ⊢[PRAAx] C.read W F T N y a)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (mx : Γ ⊢[PRAAx] C.moved W N x a) (my : Γ ⊢[PRAAx] C.moved W N y a)
    (same : Γ ⊢[PRAAx] F.sameInput x y) (dif : Γ ⊢[PRAAx] F.differences N x y) :
    Γ ⊢[PRAAx] C.divided W F T (F.multipliers N x y) N x y a := by
  have v := KernelFamily.assemble (in_kernel rx mx) (in_kernel ry my) same dif
  have right := ry.andE₂.andE₂.andE₂
  unfold KernelFamily.sameInput KernelFamily.atInput at same
  ipra_rcases same as ⟨_,_,_,cols,degree⟩
  ipra_rw [dim,cols,degree] at right using [subst_matEq,subst_matMul,subst_pack,subst_matSub,
    subst_normalized,subst_inst1]
  exact .andI v.andE₁ (RationalProjectedDifference.pair rx.andE₂.andE₂.andE₂ right v.andE₂)

#print axioms divide

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
