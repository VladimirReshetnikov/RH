import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedReduction

/-! # Data for removing the scalar in complement coordinates -/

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

structure Padding where
  matrix : PTm 1
  adjugate : PTm 1
  minor : PTm 1
  cutoff : PTm 1
  form : PTm 1
  bound : PTm 1
  embedding : PTm 1

namespace Padding

variable {C : Motion} {F : KernelFamily} {P : Padding} {a V T Q j : PTm n}

def checks (P : Padding) (C : Motion) (F : KernelFamily) (T N x : PTm n) :=
  let E := inst1 F.fieldData x
  let h := inst1 F.degree x
  let m := inst1 F.cols x*h
  let r := N*h
  let M := inst1 C.level x
  let Y := inst1 P.matrix x
  let D := inst1 P.adjugate x
  let δ := inst1 P.minor x
  let G := inst1 P.form x
  let X := inst1 P.embedding x
  let d := inst1 C.dimension x
  let s := inst1 C.referenceWidth x
  integerBasis E h ⋏ integerRect D r r ⋏
    matEq (matMul D Y r r r) (blockMetric δ N h) r r ⋏
    matEq (inst1 F.scalar x) (scaleMat (natCode M) δ h h) h h ⋏
    symmetric G m ⋏ positivePivots G m ⋏ integerMatrix G m ⋏
    lt (num 4*inst1 P.bound x) (M*M) ⋏ nonzero (determinant Y r) ⋏
    agreeTop Y (linear E (inst1 C.lower x) N N h) (inst1 P.cutoff x) r ⋏
    integerRect X d m ⋏ matEq (matMul T X m d m) (identityMat m) m m ⋏
    matEq (matMul (dual (inst1 C.metric x) (inst1 C.referenceMiddle x) d s) X s d m)
      (zeroMat s m) s m ⋏ inst1 C.degree x ≐ h

def short (P : Padding) (C : Motion) (W : GramFamily) (F : KernelFamily) (T N x y a : PTm n) :=
  let E := inst1 F.fieldData x
  let v := inst1 F.cols x
  let h := inst1 F.degree x
  let m := v*h
  let r := N*h
  let A := matMul T (C.normalized W N y a) m (inst1 C.dimension x) N
  let U := ratInv (inst1 P.matrix x) r
  tailShort (inst1 P.form x) (matMul (linear E A v N h) U m r r) m r (inst1 P.cutoff x) (inst1 P.bound x)

def multiplier (P : Padding) (F : KernelFamily) (V N x : PTm n) :=
  paddedFactor (inst1 F.fieldData x) V (inst1 P.adjugate x) (inst1 F.cols x) N (inst1 F.degree x)

ipra_subst checks [subst_inst1,subst_integerBasis,subst_integerRect,subst_matEq,subst_matMul,
  subst_blockMetric,subst_scaleMat,subst_natCode,subst_symmetric,subst_positivePivots,
  subst_integerMatrix,subst_nonzero,subst_determinant,subst_agreeTop,subst_linear,subst_identityMat,
  subst_dual,subst_zeroMat]
ipra_subst short [subst_inst1,subst_matMul,Motion.subst_normalized,subst_ratInv,subst_tailShort,
  subst_linear]
ipra_subst multiplier [subst_inst1,subst_paddedFactor]

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
