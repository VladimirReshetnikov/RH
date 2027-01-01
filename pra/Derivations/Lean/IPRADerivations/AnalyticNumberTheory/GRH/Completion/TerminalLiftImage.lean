import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridFixed
import IPRADerivations.Foundations.BoundedInduction

/-! # Preservation of the prescribed subspaces through a lift

At each step it suffices to test the transition on the preceding
projected space. The initial condition and the local tests imply
the fixed point equation on the sum of all terminal columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFixedColumns (carries subst_carries fixed_transfer)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open TerminalLiftTuple (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program) (P : PTm 2)

def atLevel (x j V : PTm n) :=
  let b := s.width x j
  same (rightMap (inst2 P j x) V b b one) V b one

def carriesAt (x p j : PTm n) :=
  carries (s.matrix s.jet x p j) (inst2 P j x) (inst2 P (succ j) x)
    (s.width x (succ j)) (s.width x j)

def carriesPath (x p m : PTm n) :=
  s.atLevel P x zero (s.start x p) ⋏
    Fm.all (lt (var 0) (Syn.shift m) ⟶ s.carriesAt P (Syn.shift x) (Syn.shift p) (var 0))

def carriesAll (x m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (count s.radix x m)) ⟶
    s.carriesPath P (Syn.shift x) (var 0) (Syn.shift m))

ipra_subst atLevel [subst_same,subst_rightMap,subst_inst2,subst_width]
ipra_subst carriesAt [subst_carries,subst_matrix,subst_inst2,subst_width]
ipra_subst carriesPath [subst_atLevel,subst_start,subst_carriesAt]
ipra_subst carriesAll [subst_count,subst_carriesPath]

variable {x p m j : PTm n}

theorem level_step (h : Γ ⊢[PRAAx] s.atLevel P x j (s.value x p j))
    (a : Γ ⊢[PRAAx] s.carriesAt P x p j) :
    Γ ⊢[PRAAx] s.atLevel P x (succ j) (s.value x p (succ j)) := by
  ipra_rw [s.advance x p j] using [subst_atLevel]
  exact fixed_transfer a h

theorem path_fixed (h : Γ ⊢[PRAAx] s.carriesPath P x p m) :
    Γ ⊢[PRAAx] s.atLevel P x m (s.value x p m) := by
  ipra_binduct_upto m using [subst_atLevel,subst_value]
  · ipra_rw [s.initial x p] using [subst_atLevel]
    exact h.andE₁
  · ipra_step [ih,hj] with [h] using [subst_atLevel,subst_value,subst_carriesPath]
    have a := h.andE₂
    ipra_specialize a at (var 0) as step with [hj]
    exact s.level_step P ih step

theorem grid_fixed (h : Γ ⊢[PRAAx] s.carriesAll P x m) :
    Γ ⊢[PRAAx] s.fixedValues (inst2 P m x) x m := by
  unfold fixedValues
  ipra_enter [hp] with [h] using [subst_carriesAll,subst_width,subst_inst2,subst_count]
  unfold carriesAll at h
  ipra_specialize h at (var 0) as path with [hp]
  exact s.path_fixed P path

theorem sum_atLevel (h : Γ ⊢[PRAAx] s.carriesAll P x m) :
    Γ ⊢[PRAAx] s.atLevel P x m (s.sum x m) :=
  s.sum_fixed (s.grid_fixed P h)

#print axioms subst_atLevel
#print axioms subst_carriesAt
#print axioms subst_carriesPath
#print axioms subst_carriesAll
#print axioms level_step
#print axioms path_fixed
#print axioms grid_fixed
#print axioms sum_atLevel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
