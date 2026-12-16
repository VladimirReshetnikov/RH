import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAfterMoves

/-! # The first correction preserves products with the fixed middle frame -/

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

theorem unchanged {Q E s d p : PTm n} (A J N : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul Q E s d p) (zeroMat s p) s p) :
    Γ ⊢[PRAAx] matEq (matMul Q (shiftLift A E J d p N) s d N) (matMul Q A s d N) s N := by
  have z := matEq_trans (matEq_symm (matMul_assoc Q E J s d p N))
    (matEq_trans (matMul_congr_left J s p N orth) (matMul_zero_left s p N J))
  exact matEq_trans (matMul_sub_right _ _ _ s d N)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ s N) z) (matSub_zero_right _ s N))

namespace Motion

def axis (C : Motion) (x : PTm n) :=
  dual (inst1 C.metric x) (inst1 C.referenceMiddle x) (inst1 C.dimension x) (inst1 C.referenceWidth x)

ipra_subst axis [subst_dual,subst_inst1]

theorem axis_normalized (a : PTm n) (setup : Γ ⊢[PRAAx] C.setup W x)
    (width : Γ ⊢[PRAAx] inst1 C.width x ≐ N) :
    let d := inst1 C.dimension x
    let s := inst1 C.referenceWidth x
    Γ ⊢[PRAAx] matEq (matMul (C.axis x) (C.normalized W N x a) s d N)
      (matMul (C.axis x) (inst1 C.middle x) s d N) s N := by
  have e := unchanged (inst1 C.middle x) (C.scaled N x) (inst1 C.width x)
    (extended_perpendicular N a setup.andE₂.andE₂.andE₂.andE₂.andE₁)
  change Γ ⊢[PRAAx] matEq (matMul (C.axis x) (C.normalized W N x a) _ _ (inst1 C.width x))
    (matMul (C.axis x) (inst1 C.middle x) _ _ (inst1 C.width x)) _ (inst1 C.width x) at e
  ipra_rw [width] at e using [subst_matEq,subst_matMul,subst_axis,subst_normalized,subst_inst1]
  exact e

#print axioms axis_normalized

end Motion
end LeanProofs.IPRA.Analysis.RationalSplitColumn
