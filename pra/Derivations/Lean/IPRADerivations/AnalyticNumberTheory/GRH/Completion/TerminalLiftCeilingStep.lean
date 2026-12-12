import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSigned

/-! Transfer a signed ceiling across a single lift. The new ceiling
is computed from the partial sum, independently of the two observed
products. We cancel only a known positive ceiling denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open TerminalLiftSigned
open TerminalLiftProduct (upper lower upper_step lower_step)
open TerminalRateCeiling (under top bottom fits)
open TerminalRateProduct (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def running (r : ZB) (I H x y J k : PTm n) (i : ZT n) :=
  let z := partialCost r J k y i
  le (upper s.num I k x*bottom J z) (top J z*lower s.den H k x)

ipra_subst running

private theorem eq_to_le {a b : ZT n} (h : Γ ⊢[PRAAx] ZT.eq a b) : Γ ⊢[PRAAx] zle a b :=
  le_congr (.eqRefl _) h (le_refl _)

theorem origin (r : ZB) (I H x y J : PTm n) (i : ZT n)
    (hj : Γ ⊢[PRAAx] le one J) (hi : Γ ⊢[PRAAx] under I H J i) :
    Γ ⊢[PRAAx] s.running r I H x y J zero i := by
  have first := fits I H J _ hj (spend hj hi (eq_to_le (TerminalLiftSigned.start r J y i)))
  dsimp only [running,upper,lower,LeanProofs.IPRA.Foundations.MixedRadix.Pl]
  ipra_rw [prod_zero (PTm.num 4*s.num) x,prod_zero s.den x,Common.mul_one_right I,Common.mul_one_right H]
  exact first

private theorem advance_ratio (U V N D a d X Y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (U*D) (N*V))
    (step : Γ ⊢[PRAAx] le (N*a*Y) (X*(D*d))) :
    Γ ⊢[PRAAx] le (U*a*Y) (X*(V*d)) := by
  apply Common.mul_cancel_le hd
  ipra_le! with [mul_le_mul_left (a*Y) h,mul_le_mul_left V step]

theorem increment (r : ZB) (I H x y J k : PTm n) (i : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] s.running r I H x y J k i)
    (hr : Γ ⊢[PRAAx] under (inst2 s.num k x) (inst2 s.den k x) J (r.val k y)) :
    Γ ⊢[PRAAx] s.running r I H x y J (succ k) i := by
  have prev := TerminalRateCeiling.paid J (partialCost r J k y i) hj
  have both := product hj prev (four _ _ _ _ hj hr)
  have comp := fits _ _ _ _ hj (spend hj both (eq_to_le (TerminalLiftSigned.step r J k y i)))
  dsimp only [running]
  ipra_rw [upper_step s.num I k x,lower_step s.den H k x]
  exact advance_ratio _ _ _ _ _ _ _ _ prev.andE₁.andE₂ h comp

#print axioms origin
#print axioms increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
