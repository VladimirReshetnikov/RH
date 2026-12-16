import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRealignment

/-! # Transport a single-frame bound along common padding data -/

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
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

namespace Padding

variable {C : Motion} {F : KernelFamily} {P : Padding} {a V T Q j : PTm n}

def same (P : Padding) (F : KernelFamily) (x y : PTm n) :=
  inst1 F.fieldData y ≐ inst1 F.fieldData x ⋏ inst1 P.matrix y ≐ inst1 P.matrix x ⋏
    inst1 P.form y ≐ inst1 P.form x ⋏ inst1 P.cutoff y ≐ inst1 P.cutoff x ⋏
    inst1 P.bound y ≐ inst1 P.bound x

ipra_subst same [subst_inst1]

theorem transport (data : Γ ⊢[PRAAx] P.same F x y) (input : Γ ⊢[PRAAx] F.sameInput x y)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (bound : Γ ⊢[PRAAx] P.short C W F T N y y a) :
    Γ ⊢[PRAAx] P.short C W F T N x y a := by
  unfold same at data
  ipra_rcases data as ⟨alg,mat,form,cut,size⟩
  unfold KernelFamily.sameInput KernelFamily.atInput at input
  ipra_rcases input as ⟨_,_,_,cols,deg⟩
  simp only [short] at bound
  ipra_rw [alg,mat,form,cut,size,cols,deg,dim] at bound using [subst_tailShort,subst_matMul,
    subst_linear,subst_ratInv,Motion.subst_normalized,subst_inst1]
  exact bound

#print axioms transport

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
