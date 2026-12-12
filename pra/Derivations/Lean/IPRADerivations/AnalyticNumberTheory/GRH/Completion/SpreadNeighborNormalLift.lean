import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdeal

/-! Arithmetic for lifting through a rank-one modification of
the identity modulo m. In both directions the input correction
uses the Bézout witness for a multiple of e = m / gcd(a,m). -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalLift

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m e u t : PTm n}

theorem cancel (x y : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] rem (x+pred m*y+y) m ≐ rem x m := by
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q := y) hm)
  ipra_lc -𝔞 y * natEq hm

theorem pivot (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (r : Γ ⊢[PRAAx] u ≐ e*t) :
    Γ ⊢[PRAAx] rem (u+pred m*(pred e*t)) m ≐ rem t m := by
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (cancel t (pred e*t) hm)
  ipra_lc natEq r + 𝔞 t * natEq he

theorem forward (x c : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (r : Γ ⊢[PRAAx] u ≐ e*t) :
    Γ ⊢[PRAAx] rem (x+pred m*(c*t)+c*(u+pred m*(pred e*t))) m ≐ rem x m :=
  (rem_add_congr hm (.eqRefl _) (rem_mul_congr hm (.eqRefl _) (pivot hm he r))).eqTrans
    (cancel x (c*t) hm)

theorem adjoint (x b : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (r : Γ ⊢[PRAAx] u ≐ e*t) :
    Γ ⊢[PRAAx] rem (x+pred m*t*b+b*(u+pred m*(t*pred e))) m ≐ rem x m := by
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (cancel x (b*(e*t)) hm)
  ipra_lc 𝔞 b * natEq r - 𝔞 (pred m) * 𝔞 t * 𝔞 b * natEq he

#print axioms forward
#print axioms adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalLift
