import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCentralData

/-! # The central transformation from matching residue labels -/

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

open RationalCosetCode (Family)
open RationalIntegralBlocks (integer_kron integer_identity)
open RationalSkew (solution subst_solution)
open RationalGrid (acts subst_acts array subst_array quotient subst_quotient)

namespace Closing

variable {Z : Closing} {C : Motion} {F : KernelFamily} {P : Padding} {I : Family}
variable {T Q j U V B : PTm n}

theorem move (base : Γ ⊢[PRAAx] P.checks C F T N x)
    (field : Γ ⊢[PRAAx] F.checks N x Q j)
    (given : Γ ⊢[PRAAx] Z.data C P F I N x)
    (pair : Γ ⊢[PRAAx] Z.compare C P F I U V B N x y)
    (same : Γ ⊢[PRAAx] I.equivalent (N*N) x y) :
    Γ ⊢[PRAAx] Z.moved C P F I U V B N x y := by
  unfold Padding.checks at base
  ipra_rcases base as ⟨basis,ia,left,scalar,_,_,_,small,_,rows,_,_,_,_⟩
  unfold KernelFamily.checks at field
  ipra_rcases field as ⟨alg,_,reg,_,_,nz,_,_,_⟩
  unfold data at given
  ipra_rcases given as ⟨id',il,ij,width,act,right⟩
  unfold compare at pair
  ipra_rcases pair as ⟨hr,hs,hb,forms,cases,read⟩
  have quot := RationalGrid.factor_difference basis il width act same read
  have pos := RationalKroneckerProduct.lt_factor_right small
  have hm : Γ ⊢[PRAAx] le one (inst1 C.level x) := by ipra_le! with [pos]
  have comm := linear_commutes (inst1 C.lower x) N alg.andE₁.andE₁ reg hm scalar
  have ik := integer_kron (integer_identity N) id'
  have m := central_pair (inst1 C.referenceTop x) (inst1 C.referenceMiddle x)
    (inst1 C.referenceWidth x) (linear_integer basis ij) quot.andE₁ ia ik hm
    (block_nonsingular N nz scalar) comm left right rows cases forms quot.andE₂
  exact .andI m.andE₁ (restrict_carries m.andE₂ hr hs hb (linear_unit _ N N alg.andE₁.andE₁))

#print axioms move

end Closing
end LeanProofs.IPRA.Analysis.RationalSplitColumn
