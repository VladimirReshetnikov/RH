import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! Charge the class count at twice the lift depth. The branching
and jet estimates are signed logarithmic bounds, so a negative
branch exponent is retained through the integer comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLiftTuple (small count_le)
open TerminalLiftProduct (upper lower)
open TerminalRateCeiling (under top bottom fits)
open TerminalRateProduct (product power)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def total (k : PTm n) (a v w : ZT n) := a+(ZT.ofNat k*v+ZT.ofNat k*v+w)

theorem log_price (I D x k P Q S J : PTm n) (a v w z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix x k S)
    (hs : Γ ⊢[PRAAx] under S one J v)
    (hb : Γ ⊢[PRAAx] under (PTm.num 4*P) Q J a)
    (hl : Γ ⊢[PRAAx] under (upper s.num I k x) (lower s.den D k x) J w)
    (hz : Γ ⊢[PRAAx] ZT.eq (total k a v w*ZT.ofNat J) (z*ZT.ofNat J)) :
    Γ ⊢[PRAAx] s.price I D x k P Q (top J z) (bottom J z) := by
  have h := power k hj hs
  have p := product hj hb (product hj (product hj h h) hl)
  have e := fits _ _ J z hj (TerminalRateProduct.change_scale hj hj p hz)
  ipra_rw [Order.pw_one_base k,one_mul one,one_mul (lower s.den D k x)] at e
  have r := count_le _ _ _ _ hc
  have c := Common.mul_le_mul (le_refl (PTm.num 4*P))
    (Common.mul_le_mul (Common.mul_le_mul r r) (le_refl (upper s.num I k x)))
  unfold price numerator divisor
  exact le_trans (Common.mul_le_mul (le_congr (mul_assoc _ _ _) (.eqRefl _) c) (le_refl _)) e

theorem at_allowance {Δ : List (Fm PTm 1)} (I H x k P Q S D u Y : PTm 1) (a v : ZT 1)
    (C : ZT 1) (hd : Δ ⊢[PRAAx] le one D)
    (hc : Δ ⊢[PRAAx] small s.radix x k S)
    (hs : Δ ⊢[PRAAx] under S one (TerminalRateBudget.scale D u) v)
    (hb : Δ ⊢[PRAAx] under (PTm.num 4*P) Q (TerminalRateBudget.scale D u) a)
    (hl : Δ ⊢[PRAAx] under (upper s.num I k x) (lower s.den H k x) (TerminalRateBudget.scale D u)
      (allowance D u Y C-a-ZT.ofNat k*v-ZT.ofNat k*v)) :
    Δ ⊢[PRAAx] s.price I H x k P Q
      (top (TerminalRateBudget.scale D u) (allowance D u Y C))
      (bottom (TerminalRateBudget.scale D u) (allowance D u Y C)) := by
  refine s.log_price I H x k P Q S _ a v _ _ (TerminalRateBudget.scale_positive D u hd) hc hs hb hl ?_
  apply ZT.derive
  simp only [total,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul]
  ring

#print axioms log_price
#print axioms at_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
