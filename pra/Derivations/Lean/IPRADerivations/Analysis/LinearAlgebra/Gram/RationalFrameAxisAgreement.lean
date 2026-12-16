import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecoder

/-! # Product agreement and a common representative determine the middle block -/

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
open RationalLatticeBox (grid subst_grid same grid_same)

namespace ProductCoordinates

variable {R : ProductCoordinates} {D : PTm 2} {T : PTm 1} {h : PTm n}

theorem after_read (row : Γ ⊢[PRAAx] R.reads D T C F P N h x)
    (setup : Γ ⊢[PRAAx] C.setup W x) (pad : Γ ⊢[PRAAx] P.checks C F (inst1 T x) N x)
    (move : Γ ⊢[PRAAx] P.realigned C W F (inst1 T x) (F.multipliers N x c) N x c a) :
    let s := inst1 C.referenceWidth x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] matEq (matMul (C.axis x) (P.middleAfter C W F N x a c) s d N)
      (matMul (inst1 R.axisMap x) (grid D N h x) s (N*h) N) s N :=
  matEq_trans (Padding.axis_after a c setup pad move.andE₂.andE₁) (matEq_symm row.andE₂.andE₁)

theorem middle (l : Γ ⊢[PRAAx] R.reads D T C F P N h x) (r : Γ ⊢[PRAAx] R.reads D T C F P N h y)
    (sx : Γ ⊢[PRAAx] C.setup W x) (sy : Γ ⊢[PRAAx] C.setup W y)
    (px : Γ ⊢[PRAAx] P.checks C F (inst1 T x) N x) (py : Γ ⊢[PRAAx] P.checks C F (inst1 T y) N y)
    (mx : Γ ⊢[PRAAx] P.realigned C W F (inst1 T x) (F.multipliers N x c) N x c a)
    (my : Γ ⊢[PRAAx] P.realigned C W F (inst1 T y) (F.multipliers N y c) N y c a)
    (u : Γ ⊢[PRAAx] R.common C x y) (basis : Γ ⊢[PRAAx] F.sameInput x y)
    (coord : Γ ⊢[PRAAx] inst1 T y ≐ inst1 T x) (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (eq : Γ ⊢[PRAAx] same D (N*N) x y h) :
    Γ ⊢[PRAAx] matEq (P.middleAfter C W F N x a c) (P.middleAfter C W F N y a c)
      (inst1 C.dimension x) N := by
  have right := after_read r sy py my
  unfold common at u
  ipra_rcases u as ⟨_,maps,rows,axis⟩
  ipra_rw [maps,rows,axis,dim] at right using [subst_inst1,subst_matEq,subst_matMul,
    Motion.subst_axis,Padding.subst_middleAfter,subst_grid]
  refine joint_injective l.andE₂.andE₂ ?_ (Padding.common_projection mx my basis coord dim)
  exact matEq_trans (after_read l sx px mx)
    (matEq_trans (matMul_congr_right _ _ _ N (grid_same eq)) (matEq_symm right))

#print axioms middle

end ProductCoordinates
end LeanProofs.IPRA.Analysis.RationalSplitColumn
