import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleParameters
import IPRADerivations.Foundations.TupleRecursion

/-! Accumulate reciprocal heights by primitive recursion. At step i the address has T−i doublings left, so the next cost uses the address with T−(i+1) doublings. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open TerminalVacuumJacobiSigmaDoubleApart (cost)
open TerminalVacuumJacobiSigmaDoubleParameters.Step (subst_cost)
open LeanProofs.IPRA.Foundations.TupleRecursion (Step vrec vrec_zero vrec_succ subst_vrec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def times (j : PTm n) (a : ZT n) := ZT.ofNat (unit j)*a
ipra_subst times [ZT.subst_mul,ZT.subst_ofNat]

def advance (B d H T i k : PTm n) (a b : ZT n) :=
  cost B d H (succ k) (times (monus T (succ i)) a) (times (monus T (succ i)) b)
ipra_subst advance

def step : Step 1 8 where
  fn i s p _ := advance (p 0) (p 1) (p 2) (p 3) i (s 0) ⟨p 4,p 5⟩ ⟨p 6,p 7⟩
  nat := by
    intro N M σ i s p j
    simp only [subst_advance]
    rfl

def clock (B d H T k i : PTm n) (a b : ZT n) :=
  vrec step 0 i (fun _ => succ k) ![B,d,H,T,a.pos,a.neg,b.pos,b.neg]

@[simp] theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (B d H T k i : PTm n) (a b : ZT n) :
    Syn.subst σ (clock B d H T k i a b) = clock (Syn.subst σ B) (Syn.subst σ d)
      (Syn.subst σ H) (Syn.subst σ T) (Syn.subst σ k) (Syn.subst σ i) (a.subst σ) (b.subst σ) := by
  simp only [clock,subst_vrec,PTm.subst_succ]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem start (B d H T k : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] clock B d H T k zero a b ≐ succ k :=
  vrec_zero step 0 (fun _ => succ k) ![B,d,H,T,a.pos,a.neg,b.pos,b.neg]

theorem next_clock (B d H T k i : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] clock B d H T k (succ i) a b ≐ advance B d H T i (clock B d H T k i a b) a b :=
  vrec_succ step 0 i (fun _ => succ k) ![B,d,H,T,a.pos,a.neg,b.pos,b.neg]

#print axioms start
#print axioms next_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleClock
