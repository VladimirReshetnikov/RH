import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMotionAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyDifferences

/-! # Reading the normalized middle block in the complement coordinates

The output list is allowed to use a different basis and to omit the
fixed axis. The same coordinate map must transport the constraint
and the differences from the representative. -/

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
open RationalColumnList (pack subst_pack)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

namespace Motion

variable {C : Motion} {F : KernelFamily} {a T : PTm n}

def read (C : Motion) (W : GramFamily) (F : KernelFamily) (T N x a : PTm n) :=
  let p := inst1 F.rows x * inst1 F.degree x
  let m := inst1 F.cols x * inst1 F.degree x
  let d := inst1 C.dimension x
  let A := C.normalized W N x a
  inst1 C.width x ≐ N ⋏ inst1 C.rows x ≐ p ⋏
    matEq (matMul (inst1 F.constraint x) T p m d) (inst1 C.constraint x) p d ⋏
    matEq (pack F.ambient m N x) (matMul T (matSub A (inst1 C.middle a) d N) m d N) m N

def divided (C : Motion) (W : GramFamily) (F : KernelFamily) (T V N x y a : PTm n) :=
  let v := inst1 F.cols x
  let h := inst1 F.degree x
  let m := v*h
  let d := inst1 C.dimension x
  let A := C.normalized W N x a
  let B := C.normalized W N y a
  integerRect V m N ⋏ matEq (matMul T (matSub A B d N) m d N)
    (matMul (blockMetric (inst1 F.scalar x) v h) V m m N) m N

ipra_subst read [subst_inst1,subst_normalized,subst_matEq,subst_pack,subst_matMul,subst_matSub]
ipra_subst divided [subst_inst1,subst_normalized,subst_integerRect,subst_matEq,subst_matMul,
  subst_matSub,subst_blockMetric]

theorem projected (rec' : Γ ⊢[PRAAx] C.read W F T N x a)
    (act : Γ ⊢[PRAAx] C.moved W N x a) :
    let Q := inst1 C.constraint x
    let q := inst1 F.rows x * inst1 F.degree x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] matEq (matMul Q (C.normalized W N x a) q d N)
      (matMul Q (inst1 C.middle a) q d N) q N := by
  have e := act.andE₂.andE₂
  ipra_rw [rec'.andE₁,rec'.andE₂.andE₁] at e using [subst_matEq,subst_matMul]
  exact e

#print axioms projected

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
