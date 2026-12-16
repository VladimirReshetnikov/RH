import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamily

/-! # From the scalar norm and the corank to the whole complement list -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralSplitting (head coords nullity construct subst_head subst_coords subst_nullity)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K D E a u v h W p m b T X Y : PTm n}
open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalPrimeValuation (nonzero)
open RationalBlockTriangular (zeroMat)
open RationalIntegralSplitting (integral_coordinates)
open RationalCosetCode (code subst_code congruent witness subst_witness)
open RationalCosetCode (Family subst_congruent)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

namespace KernelFamily

variable {F : KernelFamily} {x y i N j Q : PTm n}

def integral (F : KernelFamily) (N x m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integerRect (inst2 F.ambient (var 0) (Syn.shift x)) (Syn.shift m) one)

ipra_subst integral [Syn.shift_subst,Syn.subst_shift,subst_integerRect]

theorem columns (hx : Γ ⊢[PRAAx] F.atInput x P W u v h)
    (ix : Γ ⊢[PRAAx] F.integral N x (v*h)) :
    Γ ⊢[PRAAx] F.family.columns N x := by
  unfold Family.columns
  ipra_enter [hi] with [hx,ix] using [subst_atInput,subst_integral,subst_integerRect,subst_inst1]
  ipra_rw [point_at _ hx,width_at hx] using [subst_integerRect]
  apply read_integer
  ipra_elim ix at (var 0) with [hi] using [integral,subst_integerRect]

theorem regular (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (iw : Γ ⊢[PRAAx] integerMatrix W h) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (size : Γ ⊢[PRAAx] le (weight W h) Q)
    (rank : Γ ⊢[PRAAx] le (monus v (count P u v h)) j)
    (hx : Γ ⊢[PRAAx] F.atInput x P W u v h)
    (ix : Γ ⊢[PRAAx] F.integral N x (v*h)) :
    Γ ⊢[PRAAx] F.family.regular N x (pw Q j) := by
  have r := kernel_bound field hp hw hh iw nz size rank
  unfold Family.regular
  dsimp only
  ipra_rw [matrix_at hx,width_at hx] using
    [subst_integerMatrix,subst_nonzero,subst_determinant,subst_weight]
  exact .andI r.andE₁ (.andI r.andE₂.andE₁ (.andI r.andE₂.andE₂ (columns hx ix)))

#print axioms regular

end KernelFamily
end LeanProofs.IPRA.Analysis.RationalBlockRank
