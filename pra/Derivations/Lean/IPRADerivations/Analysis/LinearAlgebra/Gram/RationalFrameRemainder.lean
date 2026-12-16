import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePadding

/-! # Recover the multiplier of the lower block from the complement residue -/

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

theorem remainder (base : Γ ⊢[PRAAx] P.checks C F T N x)
    (field : Γ ⊢[PRAAx] F.checks N x Q j)
    (left : Γ ⊢[PRAAx] P.short C W F T N x x a) (right : Γ ⊢[PRAAx] P.short C W F T N x y a)
    (div : Γ ⊢[PRAAx] C.divided W F T V N x y a) :
    let m := inst1 F.cols x * inst1 F.degree x
    let d := inst1 C.dimension x
    let r := N*inst1 F.degree x
    let A := C.normalized W N x a
    let B := C.normalized W N y a
    let J := scaleMat (natCode (inst1 C.level x)) (inst1 C.lower x) r N
    let Z := P.multiplier F V N x
    Γ ⊢[PRAAx] integerRect Z m r ⋏ matEq (matSub (matMul T A m d N) (matMul T B m d N) m N)
      (matMul Z J m r N) m N := by
  unfold checks at base
  ipra_rcases base as ⟨basis,id',hd,hw,sg,pg,ig,small,nz,top,_,_,_,_⟩
  have eq := matEq_trans (matEq_symm (matMul_sub_right _ _ _ _ _ _)) div.andE₂
  exact reduce_difference field.andE₁.andE₁ field.andE₂.andE₂.andE₁ hd hw basis div.andE₁ id'
    sg pg ig small nz left right top eq

#print axioms remainder

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
