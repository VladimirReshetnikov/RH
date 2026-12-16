import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyRead

/-! # Test the scalar norm, ambient columns and corank in the original coordinates -/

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

def checks (F : KernelFamily) (N x Q j : PTm n) :=
  let P := inst1 F.constraint x
  let W := inst1 F.scalar x
  let u := inst1 F.rows x
  let v := inst1 F.cols x
  let h := inst1 F.degree x
  let E := inst1 F.fieldData x
  let a := inst1 F.unit x
  isRatField E a h ⋏ isBlockAlgMat E a u v h P ⋏ inRegAlg E a h W ⋏ le one h ⋏
    integerMatrix W h ⋏ nonzero (determinant W h) ⋏ le (weight W h) Q ⋏
    le (monus v (count P u v h)) j ⋏ F.integral N x (v*h)

def sameInput (F : KernelFamily) (x y : PTm n) :=
  F.atInput y (inst1 F.constraint x) (inst1 F.scalar x) (inst1 F.rows x) (inst1 F.cols x) (inst1 F.degree x)

ipra_subst checks [subst_inst1,subst_isRatField,subst_isBlockAlgMat,subst_inRegAlg,subst_integerMatrix,
  subst_nonzero,subst_determinant,subst_weight,subst_count,subst_integral]
ipra_subst sameInput [subst_atInput,subst_inst1]

theorem self (F : KernelFamily) (x : PTm n) : Γ ⊢[PRAAx] F.sameInput x x :=
  .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))))

theorem regular_of_checks (h : Γ ⊢[PRAAx] F.checks N x Q j) :
    Γ ⊢[PRAAx] F.family.regular N x (pw Q j) := by
  unfold checks at h
  ipra_rcases h as ⟨field,hp,hw,hh,iw,nz,size,rank,ix⟩
  exact regular field hp hw hh iw nz size rank (self F x) ix

theorem aligned_of_same (h : Γ ⊢[PRAAx] F.sameInput x y) : Γ ⊢[PRAAx] F.family.aligned x y :=
  aligned (self F x) h

#print axioms regular_of_checks
#print axioms aligned_of_same

end KernelFamily
end LeanProofs.IPRA.Analysis.RationalBlockRank
