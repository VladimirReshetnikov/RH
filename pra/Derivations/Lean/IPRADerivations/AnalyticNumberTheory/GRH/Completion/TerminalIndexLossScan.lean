import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexExact

/-! Sum a signed local upper bound against the prime logarithm
numerators. At a composite row the prime mask alone suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossScan

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open Primes (prime)
open TerminalGainFold (weighted)
open TerminalGainWeight (log subst_log reads)
open Valuation (isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} (e : ZB) (v : PTm 2)

def cap (D R p x : PTm n) :=
  le (D*inst2 e.pos p x) (D*inst2 e.neg p x+R*inst2 v p x)

def localCaps (D R j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶ prime (var 0) ⟶
    cap e v (Syn.shift D) (Syn.shift R) (var 0) (Syn.shift x))

def bound (D R j x : PTm n) :=
  le (D*ap2 (sumF e.pos) j x) (D*ap2 (sumF e.neg) j x+R*ap2 (sumF v) j x)

ipra_subst cap
ipra_subst localCaps [Syn.shift_subst,Syn.subst_shift,Fermat.subst_prime]
ipra_subst bound
ipra_subst reads [Syn.shift_subst,Syn.subst_shift]

theorem step (w : PTm 2) (D R p x M L : PTm n)
    (ih : Γ ⊢[PRAAx] bound (weighted e w) (v*w) D R p x)
    (read : Γ ⊢[PRAAx] inst2 w p x ≐ log M L p)
    (h : Γ ⊢[PRAAx] prime p ⟶ cap e v D R p x) :
    Γ ⊢[PRAAx] bound (weighted e w) (v*w) D R (succ p) x := by
  have add : Γ ⊢[PRAAx] cap (weighted e w) (v*w) D R p x := by
    simp only [cap,weighted,inst2_mul]
    ipra_rcases isP_01 p as off | hit with *
    · have z := read.eqTrans (mul_eq_zero_of_left off)
      ipra_rw [z]
      ipra_le!
    · have c := h.impE (prime_of_isP hit)
      unfold cap at c
      ipra_le 𝔞 (inst2 w p x)*sl c
  dsimp only [bound] at ih ⊢
  ipra_rw [sum_succ (weighted e w).pos p x,sum_succ (weighted e w).neg p x,sum_succ (v*w) p x]
  unfold cap inst2 at add
  ipra_le sl ih + sl add

theorem scan (w : PTm 2) (D R j x M L : PTm n)
    (read : Γ ⊢[PRAAx] reads w M L j x)
    (h : Γ ⊢[PRAAx] localCaps e v D R j x) :
    Γ ⊢[PRAAx] bound (weighted e w) (v*w) D R j x := by
  ipra_induct_upto j (le_QF _ _) using [subst_bound]
  · unfold bound
    ipra_rw [sum_zero (weighted e w).pos x]
    ipra_le!
  · ipra_step [ih,hp] with [h,read] using [subst_bound,subst_localCaps,subst_reads]
    ipra_specialize h at (var 0) as point with [hp] using [localCaps]
    ipra_specialize read at (var 0) as value with [hp] using [reads]
    exact step e v w _ _ _ _ _ _ ih value point

#print axioms scan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossScan
