import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRealignment
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralRestriction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralScalars
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitnessProduct

/-! # Coordinate tests for the closing transformation

The top blocks are read in dual coordinates. Only the difference
must match the array, so a common translation of both rows is allowed. -/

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

structure Closing where
  pairing : PTm 1
  selector : PTm 1
  upper : PTm 1
  middle : PTm 1

namespace Closing

variable {Z : Closing} {C : Motion} {F : KernelFamily} {P : Padding} {I : Family}
variable {T Q j U V B : PTm n}

def data (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family) (N x : PTm n) :=
  let E := inst1 F.fieldData x
  let h := inst1 F.degree x
  let r := N*h
  let δ := inst1 P.minor x
  let L := inst1 Z.pairing x
  integerMatrix δ h ⋏ integerMatrix L h ⋏ integerRect (inst1 C.lower x) r N ⋏
    inst1 I.width x ≐ h ⋏ acts E (inst1 F.unit x) L (inst1 I.matrix x) δ (inst1 C.level x) h ⋏
    matEq (matMul (inst1 P.matrix x) (inst1 P.adjugate x) r r r) (blockMetric δ N h) r r

def compare (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family)
    (U V B N x y : PTm n) :=
  let E := inst1 F.fieldData x
  let h := inst1 F.degree x
  let r := N*h
  let d := inst1 C.dimension x
  let G := inst1 C.metric x
  let L := inst1 Z.pairing x
  let R := inst1 Z.upper x
  let S := inst1 Z.upper y
  let A := inst1 Z.middle x
  let J := linear E (inst1 C.lower x) N N h
  let H := inject N h (inst1 F.unit x)
  matEq (matMul R H r r N) U r N ⋏ matEq (matMul S H r r N) V r N ⋏
    matEq (matMul A H d r N) B d N ⋏
    matEq (form G R A J r d r) (form G S A J r d r) r r ⋏
    sharedOrTop R S (inst1 P.adjugate x) (inst1 P.matrix x) J (inst1 Z.selector x)
      r (inst1 P.cutoff x) ⋏
    matEq (matSub R S r r) (matSub (array I E L N h x) (array I E L N h y) r r) r r

def correction (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family)
    (N x y : PTm n) :=
  let E := inst1 F.fieldData x
  let h := inst1 F.degree x
  let X := quotient I E (inst1 Z.pairing x) N x y
  solution (linear E (inst1 C.lower x) N N h) X (inst1 P.adjugate x)
    (blockMetric (inst1 P.minor x) N h) (N*h) (N*h)

def moved (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family)
    (U V B N x y : PTm n) :=
  let D := Z.correction C P F I N x y
  let r := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let M := inst1 C.level x
  centreFixed (inst1 C.metric x) D M (inst1 C.referenceTop x) (inst1 C.referenceMiddle x) r d
    (inst1 C.referenceWidth x) ⋏ carries D M U V B (inst1 C.lower x) r d N

ipra_subst data [subst_integerMatrix,subst_integerRect,subst_inst1,subst_acts,subst_matEq,subst_matMul,
  subst_blockMetric]
ipra_subst compare [subst_inst1,subst_matEq,subst_matMul,subst_inject,subst_form,subst_linear,
  subst_sharedOrTop,subst_matSub,subst_array]
ipra_subst correction [subst_inst1,subst_solution,subst_linear,subst_quotient,subst_blockMetric]
ipra_subst moved [subst_inst1,subst_correction,subst_centreFixed,subst_carries]

end Closing
end LeanProofs.IPRA.Analysis.RationalSplitColumn
