import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Detect a divisor before cancelling a common scalar

If c x is congruent to a multiple of c d modulo a multiple of c d,
then d divides x. For c = p and d = p^j, precision p^(j+1) suffices.
No primality assumption is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying by a unit modulo M preserves divisibility by every positive divisor of M.
The inverse law uses the remainder of one so that M = 1 is allowed. -/
theorem dvd_unit_residue_iff (x : PTm n) {m M b u : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (div : Γ ⊢[PRAAx] dvd m M) (inv : Γ ⊢[PRAAx] rem (b*u) M ≐ rem one M) :
    Γ ⊢[PRAAx] Fm.iff (dvd m (rem (x*u) M)) (dvd m x) := by
  let _ := hM
  have trim := rem_rem_of_dvd (x := x*u) div
  have unit := rem_congr_of_dvd div inv
  have swap : Γ ⊢[PRAAx] x*u*b ≐ b*u*x := by ipra_ring
  have back := (congrAp2 remF swap (.eqRefl m)).eqTrans
    ((rem_mul_right_congr x hm unit).eqTrans (congrAp2 remF (one_mul x) (.eqRefl m)))
  exact .andI (.impI (back.wk.eqSymm.eqTrans
      (dvd_mul_all b (trim.wk.eqSymm.eqTrans Prf.hyp0))))
    (.impI (trim.wk.eqTrans (dvd_mul_all u Prf.hyp0)))

theorem dvd_of_scaled_residue {c d M x y : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le one M) (div : Γ ⊢[PRAAx] dvd (c*d) M)
    (eq : Γ ⊢[PRAAx] rem (c*x) M ≐ rem (c*d*y) M) :
    Γ ⊢[PRAAx] dvd d x := by
  let _ := hd
  let _ := hM
  have scaled := (rem_congr_of_dvd div eq).eqTrans (dvd_of_multiple (.eqRefl (c*d*y)))
  exact dvd_of_multiple (Common.mul_cancel_eq (Common.pos_of_one_le hc)
    ((factor_of_dvd scaled).eqTrans (mul_assoc _ _ _)))

theorem power_dvd_of_scaled_residue (p k j x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] le (succ j) k)
    (eq : Γ ⊢[PRAAx] rem (p*x) (pw p k) ≐ rem (pw p (succ j)*y) (pw p k)) :
    Γ ⊢[PRAAx] dvd (pw p j) x := by
  have step := (pw_succ (Γ := Γ) p j).eqTrans (mul_comm _ _)
  refine dvd_of_scaled_residue (x := x) (y := y) hp (pw_one_le hp j) (pw_one_le hp k) ?_
    (eq.eqTrans (congrAp2 remF (congrMul step (.eqRefl _)) (.eqRefl _)))
  exact dvd_congr_left step (Common.pw_dvd_of_le p hj)

#print axioms dvd_unit_residue_iff
#print axioms dvd_of_scaled_residue
#print axioms power_dvd_of_scaled_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
