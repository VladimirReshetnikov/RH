import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAxis

/-! # Both corrections preserve the coordinates paired with the reference -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockRank (KernelFamily)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_congr_matEq matSub_zero_right)
open RationalMetricPairing (GramFamily shiftLift subst_shiftLift)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C : Motion} {F : KernelFamily} {P : Padding} {W : GramFamily}
variable {a c N x y : PTm n}

namespace Padding

theorem axis_after (a c : PTm n) {T : PTm n}
    (setup : Γ ⊢[PRAAx] C.setup W x) (pad : Γ ⊢[PRAAx] P.checks C F T N x)
    (width : Γ ⊢[PRAAx] inst1 C.width x ≐ N) :
    let d := inst1 C.dimension x
    let s := inst1 C.referenceWidth x
    Γ ⊢[PRAAx] matEq (matMul (C.axis x) (P.middleAfter C W F N x a c) s d N)
      (matMul (C.axis x) (inst1 C.middle x) s d N) s N := by
  intro d s
  let h := inst1 F.degree x
  let m := inst1 F.cols x*h
  let Z := P.multiplier F (F.multipliers N x c) N x
  unfold checks at pad
  ipra_rcases pad as ⟨_,_,_,_,_,_,_,_,_,_,_,_,orth,_⟩
  have e := matEq_trans (matEq_symm (matMul_assoc (C.axis x) _ Z s d m (N*h)))
    (matEq_trans (matMul_congr_left Z s m (N*h) orth) (matMul_zero_left s m (N*h) Z))
  exact matEq_trans (unchanged _ _ N e) (Motion.axis_normalized a setup width)

#print axioms axis_after

end Padding
end LeanProofs.IPRA.Analysis.RationalSplitColumn
