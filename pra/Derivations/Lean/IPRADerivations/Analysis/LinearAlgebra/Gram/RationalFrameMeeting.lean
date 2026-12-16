import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAfterMoves

/-! # Compare the transformed frames in all three row blocks -/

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
variable {a c : PTm n}
open RationalBlockTriangular (matEq_vcatMat)

def geometry (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  let r := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let R := P.upperAfter C W F N x a c
  let S := P.upperAfter C W F N y a c
  let A := P.middleAfter C W F N x a c
  let B := P.middleAfter C W F N y a c
  matEq A B d N ⋏ matEq (inst1 C.lower x) (inst1 C.lower y) r N ⋏ Z.compare C P F I R S A N x y

def meeting (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  let r := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let R := P.upperAfter C W F N x a c
  let S := P.upperAfter C W F N y a c
  let A := P.middleAfter C W F N x a c
  let B := P.middleAfter C W F N y a c
  let q := r+(d+r)
  let D := Z.correction C P F I N x y
  let M := inst1 C.level x
  centreFixed (inst1 C.metric x) D M (inst1 C.referenceTop x) (inst1 C.referenceMiddle x) r d
      (inst1 C.referenceWidth x) ⋏
    matEq (matMul (centre D M r d) (stack R A (inst1 C.lower x) r d N) q q N)
      (stack S B (inst1 C.lower y) r d N) q N

ipra_subst geometry [subst_inst1,Padding.subst_upperAfter,Padding.subst_middleAfter,subst_matEq,subst_compare]
ipra_subst meeting [subst_inst1,Padding.subst_upperAfter,Padding.subst_middleAfter,subst_correction,
  subst_centreFixed,subst_matEq,subst_matMul,subst_centre,subst_stack]

theorem meet (base : Γ ⊢[PRAAx] P.checks C F T N x)
    (field : Γ ⊢[PRAAx] F.checks N x Q j)
    (given : Γ ⊢[PRAAx] Z.data C P F I N x)
    (pair : Γ ⊢[PRAAx] Z.geometry C W P F I N x y a c)
    (same : Γ ⊢[PRAAx] I.equivalent (N*N) x y) :
    Γ ⊢[PRAAx] Z.meeting C W P F I N x y a c := by
  have m := move base field given pair.andE₂.andE₂ same
  exact .andI m.andE₁ (matEq_trans m.andE₂
    (matEq_vcatMat (matEq_refl _ _ N) (matEq_vcatMat pair.andE₁ pair.andE₂.andE₁)))

#print axioms meet

end Closing
end LeanProofs.IPRA.Analysis.RationalSplitColumn
