import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMotion

/-! # A retained frame and its move to a given representative -/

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

namespace Motion

variable {C : Motion}

def moved (C : Motion) (W : GramFamily) (N x y : PTm n) :=
  let E := C.correction W N x y
  let G := inst1 C.metric x
  let H := inst1 C.halfForm x
  let M := inst1 C.level x
  let p := N*inst1 C.degree x
  let d := inst1 C.dimension x
  let w := p+(d+p)
  let R := inst1 C.upper x
  let A := inst1 C.middle x
  let J := inst1 C.lower x
  let q := inst1 C.rows x
  let t := inst1 C.width x
  let A' := C.normalized W N x y
  let Q := inst1 C.constraint x
  fixed G H E M (inst1 C.referenceTop x) (inst1 C.referenceMiddle x) p d (inst1 C.referenceWidth x) ⋏
    matEq (matMul (eichler G H E M p d) (stack R A J p d t) w w t)
      (stack (top G H E M R A J p d t) A' J p d t) w t ⋏
    matEq (matMul Q A' q d t) (matMul Q (inst1 C.middle y) q d t) q t

ipra_subst moved [subst_inst1,subst_correction,subst_fixed,subst_matEq,subst_matMul,
  subst_eichler,subst_stack,subst_top,subst_normalized]

theorem act (base : Γ ⊢[PRAAx] C.setup W x) (recov : Γ ⊢[PRAAx] W.recovered N x y)
    (left : Γ ⊢[PRAAx] C.realizes W N x x) (right : Γ ⊢[PRAAx] C.realizes W N x y) :
    Γ ⊢[PRAAx] C.moved W N x y := by
  unfold setup at base
  ipra_rcases base as ⟨split,ig,ih,il,orth,comm⟩
  exact .andI (expanded_fixed _ _ split ig ih recov il orth)
    (extended_action _ _ _ recov comm left right)

#print axioms act

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
