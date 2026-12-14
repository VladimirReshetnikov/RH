import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Detect a divisor before cancelling a common scalar

If c x is congruent to a multiple of c d modulo a multiple of c d,
then d divides x. For c = p and d = p^j, precision p^(j+1) suffices.
No primality assumption is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dvd_of_scaled_residue {c d M x y : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le one M) (div : Γ ⊢[PRAAx] dvd (c*d) M)
    (eq : Γ ⊢[PRAAx] rem (c*x) M ≐ rem (c*d*y) M) :
    Γ ⊢[PRAAx] dvd d x := by
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hc hd)
  have factor := eq_of_dvd' pos div
  have trim := fun z => Division.rem_rem_of_mul (x := z) pos (Common.pos_of_one_le hM) factor
  have scaled : Γ ⊢[PRAAx] dvd (c*d) (c*x) :=
    (trim _).eqSymm.eqTrans ((congrAp2 remF eq (.eqRefl _)).eqTrans
      ((trim _).eqTrans (dvd_of_eq' pos (.eqRefl (c*d*y)))))
  exact dvd_of_eq' (Common.pos_of_one_le hd) (Common.mul_cancel_eq (Common.pos_of_one_le hc)
    ((eq_of_dvd' pos scaled).eqTrans (mul_assoc _ _ _)))

theorem power_dvd_of_scaled_residue (p k j x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] le (succ j) k)
    (eq : Γ ⊢[PRAAx] rem (p*x) (pw p k) ≐ rem (pw p (succ j)*y) (pw p k)) :
    Γ ⊢[PRAAx] dvd (pw p j) x := by
  have step := (pw_succ (Γ := Γ) p j).eqTrans (mul_comm _ _)
  refine dvd_of_scaled_residue (x := x) (y := y) hp (pw_one_le hp j) (pw_one_le hp k) ?_
    (eq.eqTrans (congrAp2 remF (congrMul step (.eqRefl _)) (.eqRefl _)))
  have factor := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans (pw_add _ _ _)
  exact dvd_of_eq' (Common.pos_of_one_le (Common.one_le_mul _ _ hp (pw_one_le hp j)))
    (factor.eqTrans (congrMul step (.eqRefl _)))

#print axioms dvd_of_scaled_residue
#print axioms power_dvd_of_scaled_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
