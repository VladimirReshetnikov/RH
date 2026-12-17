import IPRADerivations.Foundations.TerminalLiftTuple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftProduct

/-! The finite lift program applies a matrix at each pair of
consecutive classes. The source and the dimensions are read from
the same data. The loop consumes one tuple in increasing order. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open TerminalLiftTuple (digit edge)

structure Program where
  radix : PTm 2
  dim : PTm 2
  source : PTm 2
  jet : PTm 2
  ideal : PTm 2
  num : PTm 2
  den : PTm 2
  err : PTm 2
  prec : PTm 2

namespace Program

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def width (x j : PTm n) := inst2 s.dim j x
def start (x p : PTm n) := inst2 s.source (digit s.radix x p zero) x
def matrix (f : PTm 2) (x p j : PTm n) := inst2 f (edge s.radix x p j) x
def applyAt (f : PTm 2) (x p j V : PTm n) :=
  rightMap (s.matrix f x p j) V (s.width x (succ j)) (s.width x j) one

def base : PTm 1 := s.start (fstT (var 0)) (sndT (var 0))
def step : PTm 3 := s.applyAt s.jet (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)
def value (x p j : PTm n) := ap2 (rec2 s.base s.step) j (pairT x p)
def reference (x p j : PTm n) := s.applyAt s.ideal x p j (s.value x p j)

ipra_subst width
ipra_subst start
ipra_subst matrix
ipra_subst applyAt
ipra_subst value
ipra_subst reference

theorem initial (x p : PTm n) : Γ ⊢[PRAAx] s.value x p zero ≐ s.start x p := by
  have a := rec2_zero (Γ := Γ) s.base s.step (pairT x p)
  simp only [base,subst_start,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero] at a
  ipra_rw [fst_pair x p,snd_pair x p] at a using [subst_start]
  exact a

theorem advance (x p j : PTm n) :
    Γ ⊢[PRAAx] s.value x p (succ j) ≐ s.applyAt s.jet x p j (s.value x p j) := by
  have a := rec2_succ (Γ := Γ) s.base s.step j (pairT x p)
  simp only [step,subst_applyAt,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at a
  ipra_rw [fst_pair x p,snd_pair x p] at a using [subst_applyAt]
  exact a

#print axioms initial
#print axioms advance

end Program

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel
