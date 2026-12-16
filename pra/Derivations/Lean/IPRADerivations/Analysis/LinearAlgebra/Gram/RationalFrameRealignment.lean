import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSecondAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRemainder

/-! # Align the complement projections of two frames after their first moves -/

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

namespace Padding

variable {C : Motion} {F : KernelFamily} {P : Padding} {a V T Q j : PTm n}

def realigned (P : Padding) (C : Motion) (W : GramFamily) (F : KernelFamily) (T V N x y a : PTm n) :=
  let h := inst1 F.degree x
  let m := inst1 F.cols x*h
  let r := N*h
  let d := inst1 C.dimension x
  let G := inst1 C.metric x
  let H := inst1 C.halfForm x
  let M := inst1 C.level x
  let J := inst1 C.lower x
  let E := matMul (inst1 P.embedding x) (P.multiplier F V N x) d m r
  let R := top G H (C.correction W N x a) M (inst1 C.upper x) (inst1 C.middle x) J r d N
  inst1 C.degree x ≐ h ⋏ inst1 C.width x ≐ N ⋏
    fixed G H E M (inst1 C.referenceTop x) (inst1 C.referenceMiddle x) r d (inst1 C.referenceWidth x) ⋏
    alignedBy G H E M R (C.normalized W N x a) J (C.normalized W N y a) T r d m N

ipra_subst realigned [subst_inst1,subst_matMul,subst_multiplier,subst_top,Motion.subst_correction,
  subst_fixed,subst_alignedBy,Motion.subst_normalized]

theorem realign (setup : Γ ⊢[PRAAx] C.setup W x) (rec' : Γ ⊢[PRAAx] C.read W F T N x a)
    (base : Γ ⊢[PRAAx] P.checks C F T N x)
    (field : Γ ⊢[PRAAx] F.checks N x Q j)
    (left : Γ ⊢[PRAAx] P.short C W F T N x x a) (right : Γ ⊢[PRAAx] P.short C W F T N x y a)
    (div : Γ ⊢[PRAAx] C.divided W F T V N x y a) :
    Γ ⊢[PRAAx] P.realigned C W F T V N x y a := by
  have z := remainder base field left right div
  unfold checks at base
  ipra_rcases base as ⟨_,_,_,_,_,_,_,_,_,_,ix,inv,orth,deg⟩
  unfold Motion.setup at setup
  ipra_rcases setup as ⟨split,ig,ih,_,_,_⟩
  exact .andI deg (.andI rec'.andE₁ (.andI (embedded_fixed _ _ split ig ih ix z.andE₁ orth)
    (align_projection _ _ _ inv z.andE₂)))

#print axioms realign

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
