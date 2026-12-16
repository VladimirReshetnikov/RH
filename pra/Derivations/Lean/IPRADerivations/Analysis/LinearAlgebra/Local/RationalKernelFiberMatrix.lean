import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFiberZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnListImage

/-! # Packing kernel multipliers for two lists of columns

The matrix of multipliers uses a common scalar action. Its columns
are read from the kernel lifts of corresponding pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank.KernelFamily

open_ipra
open RationalColumnList (pack subst_pack)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : KernelFamily} {N x y i : PTm n}

def multiplierList (F : KernelFamily) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  kernelLift (inst1 F.constraint x) (inst1 F.scalar x) (inst1 F.rows x) (inst1 F.cols x)
    (inst1 F.degree x) (inst2 F.ambient (var 0) x) (inst2 F.ambient (var 0) y)

def multipliers (F : KernelFamily) (N x y : PTm n) :=
  pack F.multiplierList (inst1 F.cols x * inst1 F.degree x) N (pairT x y)

def assembled (F : KernelFamily) (N x y : PTm n) :=
  let v := inst1 F.cols x
  let h := inst1 F.degree x
  let m := v*h
  let W := inst1 F.scalar x
  let V := F.multipliers N x y
  integerRect V m N ⋏ matEq (matSub (pack F.ambient m N x) (pack F.ambient m N y) m N)
    (matMul (blockMetric W v h) V m m N) m N

ipra_subst multipliers [subst_pack,subst_inst1]
ipra_subst assembled [subst_inst1,subst_multipliers,subst_integerRect,subst_matEq,subst_matMul,
  subst_pack,subst_matSub,subst_blockMetric]

theorem multiplier_at (F : KernelFamily) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 F.multiplierList i (pairT x y) ≐
      kernelLift (inst1 F.constraint x) (inst1 F.scalar x) (inst1 F.rows x) (inst1 F.cols x)
        (inst1 F.degree x) (inst2 F.ambient i x) (inst2 F.ambient i y) := by
  rw [inst2]
  simp [multiplierList,subst_kernelLift,subst_inst1,subst_inst2]
  ipra_rw [fst_pair x y,snd_pair x y] using [subst_kernelLift,subst_inst1,subst_inst2]

theorem assemble (sx : Γ ⊢[PRAAx] F.vanishes N x) (sy : Γ ⊢[PRAAx] F.vanishes N y)
    (a : Γ ⊢[PRAAx] F.sameInput x y) (h : Γ ⊢[PRAAx] F.differences N x y) :
    Γ ⊢[PRAAx] F.assembled N x y := by
  refine .andI (RationalColumnList.integral ?_) (matEq_symm (RationalColumnList.image ?_))
  · unfold RationalColumnList.integralList
    ipra_enter [hi] with [sx,sy,a,h] using [subst_integerRect,subst_inst1,subst_vanishes,
      subst_sameInput,subst_differences]
    ipra_rw [multiplier_at] using [subst_integerRect]
    exact (equation sx sy a h hi).andE₁
  · unfold RationalColumnList.solves
    ipra_enter [hi] with [sx,sy,a,h] using [subst_matEq,subst_matMul,subst_matSub,subst_inst1,
      subst_blockMetric,subst_vanishes,subst_sameInput,subst_differences]
    ipra_rw [multiplier_at] using [subst_matEq,subst_matMul]
    exact matEq_symm (equation sx sy a h hi).andE₂.andE₂

#print axioms assemble

end LeanProofs.IPRA.Analysis.RationalBlockRank.KernelFamily
