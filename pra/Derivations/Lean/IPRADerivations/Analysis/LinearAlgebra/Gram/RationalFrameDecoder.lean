import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProductGrid
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAxisMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSharedProjection

/-! # Reading the non-isotropic coordinates from product columns

The same products give the lower rows and the pairings of the middle
rows against the reference. A left inverse for those pairings together
with the complement projection then determines the middle rows. -/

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

structure ProductCoordinates where
  lowerMap : PTm 1
  axisMap : PTm 1
  sectionMap : PTm 1

namespace ProductCoordinates

variable {R : ProductCoordinates} {D : PTm 2} {T : PTm 1} {h : PTm n}

def reads (R : ProductCoordinates) (D : PTm 2) (T : PTm 1) (C : Motion) (F : KernelFamily)
    (P : Padding) (N h x : PTm n) :=
  let d := inst1 C.dimension x
  let s := inst1 C.referenceWidth x
  let r := N*inst1 F.degree x
  let m := inst1 F.cols x*inst1 F.degree x
  let G := grid D N h x
  matEq (matMul (inst1 R.lowerMap x) G r (N*h) N) (inst1 C.lower x) r N ⋏
    matEq (matMul (inst1 R.axisMap x) G s (N*h) N)
      (matMul (C.axis x) (inst1 C.middle x) s d N) s N ⋏
    matEq (matAdd (matMul (inst1 R.sectionMap x) (C.axis x) d s d)
      (matMul (inst1 P.embedding x) (inst1 T x) d m d) d d) (identityMat d) d d

def common (R : ProductCoordinates) (C : Motion) (x y : PTm n) :=
  inst1 R.lowerMap y ≐ inst1 R.lowerMap x ⋏ inst1 R.axisMap y ≐ inst1 R.axisMap x ⋏
    inst1 C.referenceWidth y ≐ inst1 C.referenceWidth x ⋏ C.axis y ≐ C.axis x

ipra_subst reads [subst_inst1,subst_grid,subst_matEq,subst_matAdd,subst_matMul,Motion.subst_axis,
  subst_identityMat]
ipra_subst common [subst_inst1,Motion.subst_axis]

theorem lower (l : Γ ⊢[PRAAx] R.reads D T C F P N h x) (r : Γ ⊢[PRAAx] R.reads D T C F P N h y)
    (u : Γ ⊢[PRAAx] R.common C x y) (basis : Γ ⊢[PRAAx] F.sameInput x y)
    (eq : Γ ⊢[PRAAx] same D (N*N) x y h) :
    Γ ⊢[PRAAx] matEq (inst1 C.lower x) (inst1 C.lower y) (N*inst1 F.degree x) N := by
  have right := r.andE₁
  have deg := basis.andE₂.andE₂.andE₂.andE₂
  ipra_rw [u.andE₁,deg] at right using [subst_inst1,subst_matMul,subst_matEq,subst_grid]
  exact matEq_trans (matEq_symm l.andE₁)
    (matEq_trans (matMul_congr_right _ _ _ N (grid_same eq)) right)

#print axioms lower

end ProductCoordinates
end LeanProofs.IPRA.Analysis.RationalSplitColumn
