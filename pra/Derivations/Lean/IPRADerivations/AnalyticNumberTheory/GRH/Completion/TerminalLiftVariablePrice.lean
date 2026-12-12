import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCeilingStep

/-! An arbitrary list of varying signed bounds. The logarithm
hypotheses can have quantifiers. The sole induction predicate is
an inequality between products of natural terms. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open TerminalLiftSigned
open TerminalLiftTuple (small)
open TerminalRateCeiling (under top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def localLogs (r : ZB) (x y J k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    under (inst2 s.num (var 0) (Syn.shift x)) (inst2 s.den (var 0) (Syn.shift x))
      (Syn.shift J) (r.val (var 0) (Syn.shift y)))

def variableCost (r : ZB) (y J k : PTm n) (i a v : ZT n) :=
  total k (charge J a) v (partialCost r J k y i+ZT.ofNat one)

ipra_subst localLogs [Syn.subst_shift,Syn.shift_subst]

theorem accumulated (r : ZB) (I H x y J k : PTm n) (i : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hi : Γ ⊢[PRAAx] under I H J i)
    (h : Γ ⊢[PRAAx] s.localLogs r x y J k) :
    Γ ⊢[PRAAx] s.running r I H x y J k i := by
  ipra_induct_upto k (le_QF _ _) using [subst_running]
  · exact s.origin _ _ _ _ _ _ _ hj hi
  · ipra_step [ih,hk] with [hj] using [subst_running]
    exact s.increment _ _ _ _ _ _ _ _ hj ih (h.allOpen.wk.wk.impE hk)

theorem variable_price (r : ZB) (I H x y k P Q S J : PTm n) (i a v z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix x k S)
    (hs : Γ ⊢[PRAAx] under S one J v)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (hi : Γ ⊢[PRAAx] under I H J i)
    (h : Γ ⊢[PRAAx] s.localLogs r x y J k)
    (hz : Γ ⊢[PRAAx] zle (variableCost r y J k i a v) z) :
    Γ ⊢[PRAAx] s.price I H x k P Q (top J z) (bottom J z) :=
  s.majorant I H x k P Q S J (top J (partialCost r J k y i)) (bottom J (partialCost r J k y i))
    a v _ z hj hc hs hb (s.accumulated r I H x y J k i hj hi h)
    (TerminalRateCeiling.paid J _ hj) hz

#print axioms accumulated
#print axioms variable_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
