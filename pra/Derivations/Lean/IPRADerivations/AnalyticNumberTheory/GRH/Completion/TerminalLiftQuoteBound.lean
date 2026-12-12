import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuoted

/-! Once the local fractions have been set, all translates and all
support columns share the same signed price. A single inequality
on the sum of the local logs suffices, independently of the path. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open TerminalLiftSigned
open TerminalLiftTuple (small)
open TerminalRateCeiling (under top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

ipra_subst charge
ipra_subst total
ipra_subst perClass
ipra_subst classes
ipra_subst variableCost

def within (r : ZB) (y J k X : PTm n) (i a z : ZT n) :=
  zle (variableCost r y J k i a (perClass J X)) z

ipra_subst within

theorem quoted_price (r : ZB) (I H P Q p y J k X : PTm n) (i a z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix (pairT p (pairT J y)) k (classes X))
    (hi : Γ ⊢[PRAAx] under I H J i)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (hz : Γ ⊢[PRAAx] within r y J k X i a z) :
    Γ ⊢[PRAAx] (s.withRates r).price I H (pairT p (pairT J y)) k P Q (top J z) (bottom J z) :=
  (s.withRates r).variable_price r I H _ y k P Q (classes X) J i a (perClass J X) z hj hc
    (radix_price _ X hj) hb hi (s.local_logs r p y J k hj) hz

#print axioms quoted_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
