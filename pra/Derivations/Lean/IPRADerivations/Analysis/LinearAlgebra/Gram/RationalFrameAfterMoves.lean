import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCentralStep

/-! # Read the top and middle blocks after the two representative choices -/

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

namespace Padding

variable {C : Motion} {F : KernelFamily} {P : Padding} {a c : PTm n}

def second (P : Padding) (C : Motion) (F : KernelFamily) (N x c : PTm n) :=
  let h := inst1 F.degree x
  let Z := P.multiplier F (F.multipliers N x c) N x
  matMul (inst1 P.embedding x) Z (inst1 C.dimension x) (inst1 F.cols x*h) (N*h)

def upperAfter (P : Padding) (C : Motion) (W : GramFamily) (F : KernelFamily) (N x a c : PTm n) :=
  let r := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let G := inst1 C.metric x
  let H := inst1 C.halfForm x
  let M := inst1 C.level x
  let J := inst1 C.lower x
  let R := top G H (C.correction W N x a) M (inst1 C.upper x) (inst1 C.middle x) J r d N
  top G H (P.second C F N x c) M R (C.normalized W N x a) J r d N

def middleAfter (P : Padding) (C : Motion) (W : GramFamily) (F : KernelFamily) (N x a c : PTm n) :=
  let r := N*inst1 F.degree x
  let J := scaleMat (natCode (inst1 C.level x)) (inst1 C.lower x) r N
  shiftLift (C.normalized W N x a) (P.second C F N x c) J (inst1 C.dimension x) r N

ipra_subst second [subst_inst1,subst_multiplier,KernelFamily.subst_multipliers,subst_matMul]
ipra_subst upperAfter [subst_inst1,subst_top,Motion.subst_correction,subst_second,Motion.subst_normalized]
ipra_subst middleAfter [subst_inst1,subst_shiftLift,Motion.subst_normalized,subst_second,
  subst_scaleMat,subst_natCode]

theorem after_projected {T : PTm n}
    (move : Γ ⊢[PRAAx] P.realigned C W F T (F.multipliers N x c) N x c a) :
    let m := inst1 F.cols x * inst1 F.degree x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] matEq (matMul T (P.middleAfter C W F N x a c) m d N)
      (matMul T (C.normalized W N c a) m d N) m N :=
  move.andE₂.andE₂.andE₂.andE₂

#print axioms after_projected

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
