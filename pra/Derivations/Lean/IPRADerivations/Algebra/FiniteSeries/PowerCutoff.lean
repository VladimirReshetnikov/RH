import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.Rectangle

/-! # Powers beyond the precision of a finite series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_vanish_trivial (q F N A : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N A zero := by
  unfold jetVanish
  ipra_enter [_hi,h]
  exact lt_zero_absurd _ h

theorem jet_power_out (q F R S N A a i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*i)) :
    Γ ⊢[PRAAx] jetPower q F R S N A i ≐ jetZero q F N :=
  (jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    (jet_vanish_zero_mul _ _ _ _ _ _ _ _ _ (jet_vanish_trivial _ _ _ _)
      (jet_vanish_power _ _ _ _ _ _ _ _ hA)
      (le_trans endAt (le_add_left _ _)))

theorem jet_iterated_power_out (q F R S N A p T a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (hj : Γ ⊢[PRAAx] le T j) :
    Γ ⊢[PRAAx] jetPower q F R S N A (pw p j) ≐ jetZero q F N :=
  jet_power_out _ _ _ _ _ _ _ _ hq hF hR hA
    (le_trans endAt (mul_le_mul_left a (pw_le_pw_exp hp hj)))

#print axioms jet_vanish_trivial
#print axioms jet_power_out
#print axioms jet_iterated_power_out

end LeanProofs.IPRA.Algebra.FiniteSeries
