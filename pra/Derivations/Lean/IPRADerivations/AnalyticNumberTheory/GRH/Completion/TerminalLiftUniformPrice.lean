import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound

/-! The common per-lift estimate gives a direct power comparison.
Only one logarithm of the common gain is required. The arithmetical
program may use any smaller, stage-dependent numerator/denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open TerminalLiftTuple (small)
open TerminalRateCeiling (under top bottom)
open TerminalRateProduct (product power)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def uniformCost (J k : PTm n) (i a v r : ZT n) :=
  total k (charge J a) v (i+ZT.ofNat k*charge J r)

theorem uniform_price (I H x k P Q S J U V : PTm n) (i a v r z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix x k S)
    (hs : Γ ⊢[PRAAx] under S one J v)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (hi : Γ ⊢[PRAAx] under I H J i)
    (hr : Γ ⊢[PRAAx] under U V J r)
    (h : Γ ⊢[PRAAx] s.slopes x k U V)
    (hz : Γ ⊢[PRAAx] zle (uniformCost J k i a v r) z) :
    Γ ⊢[PRAAx] s.price I H x k P Q (top J z) (bottom J z) :=
  s.majorant I H x k P Q S J (I*pw (PTm.num 4*U) k) (H*pw V k) a v
    (i+ZT.ofNat k*charge J r) z hj hc hs hb (s.product_bound _ _ _ _ _ _ h)
    (product hj hi (power k hj (four U V J r hj hr))) hz

theorem uniform_ceilings (x k J X : PTm n) (i a r z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix x k (classes X))
    (h : Γ ⊢[PRAAx] s.slopes x k (top J r) (bottom J r))
    (hz : Γ ⊢[PRAAx] zle
      (uniformCost J k (i+ZT.ofNat one) (a+ZT.ofNat one) (perClass J X) (r+ZT.ofNat one)) z) :
    Γ ⊢[PRAAx] s.price (top J i) (bottom J i) x k (top J a) (bottom J a) (top J z) (bottom J z) :=
  s.uniform_price _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hc (radix_price _ _ hj)
    (TerminalRateCeiling.paid J a hj) (TerminalRateCeiling.paid J i hj)
    (TerminalRateCeiling.paid J r hj) h hz

#print axioms uniform_price
#print axioms uniform_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
