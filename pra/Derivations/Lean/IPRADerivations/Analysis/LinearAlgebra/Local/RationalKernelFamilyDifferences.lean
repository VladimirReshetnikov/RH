import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyTests

/-! # Scalar multiples recovered from the complement labels

For each pair of columns with the same constraint value the
difference is a scalar multiple of an integral kernel column. -/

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
open RationalBlockAlgebraDeterminant (subst_isRatField subst_isBlockAlgMat)
open RationalStarAlgebraTraceForm (subst_inRegAlg)
open RationalBlockTriangular (subst_zeroMat)

def multiple (P W u v h X Y : PTm n) :=
  let V := kernelLift P W u v h X Y
  let m := v*h
  let b := u*h
  matEq (matMul P X b m one) (matMul P Y b m one) b one ⟶
    integerRect V m one ⋏ matEq (matMul P V b m one) (zeroMat b one) b one ⋏
    matEq (matSub X Y m one) (matMul (blockMetric W v h) V m m one) m one

def comparison (F : KernelFamily) (i x y : PTm n) :=
  multiple (inst1 F.constraint x) (inst1 F.scalar x) (inst1 F.rows x) (inst1 F.cols x)
    (inst1 F.degree x) (inst2 F.ambient i x) (inst2 F.ambient i y)

def differences (F : KernelFamily) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ F.comparison (var 0) (Syn.shift x) (Syn.shift y))

ipra_subst multiple [subst_kernelLift,subst_matMul,subst_matEq,subst_integerRect,subst_zeroMat,
  subst_matSub,subst_blockMetric]
ipra_subst comparison [subst_multiple,subst_inst1]
ipra_subst differences [Syn.shift_subst,Syn.subst_shift,subst_comparison]

theorem one_difference (h : Γ ⊢[PRAAx] F.checks N x Q j) (match' : Γ ⊢[PRAAx] F.sameInput x y)
    (eq : Γ ⊢[PRAAx] F.family.equivalent N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] F.comparison i x y := by
  unfold checks at h
  ipra_rcases h as ⟨field,hp,hw,hh,_⟩
  unfold comparison multiple
  ipra_enter [same] with [field,hp,hw,hh,match',eq,hi]
  exact recover field hp hw hh (self F x) match' eq hi same

theorem differences_of_labels (h : Γ ⊢[PRAAx] F.checks N x Q j)
    (match' : Γ ⊢[PRAAx] F.sameInput x y) (eq : Γ ⊢[PRAAx] F.family.equivalent N x y) :
    Γ ⊢[PRAAx] F.differences N x y := by
  unfold differences
  ipra_enter [hi] with [h,match',eq] using
    [subst_checks,subst_sameInput,Family.subst_equivalent,subst_comparison]
  exact one_difference h match' eq hi

#print axioms differences_of_labels

end KernelFamily
end LeanProofs.IPRA.Analysis.RationalBlockRank
