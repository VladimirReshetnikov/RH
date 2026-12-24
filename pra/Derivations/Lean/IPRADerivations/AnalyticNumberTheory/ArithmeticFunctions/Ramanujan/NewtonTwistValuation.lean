import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistProduct
import IPRADerivations.Foundations.ExponentOrder

/-! # A common valuation allowance for the positive twists

Raising the dividing power of each term to the common exponent suffices.
The same exponent of p in the charge works throughout the twist range,
including when the range is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le)
open Valuation (val val_dvd pw_val_le exponent_le_of_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t e p b : PTm n}

/-- Each powered term supplies all smaller powers of the base. -/
theorem dvd_charge_of_le (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hb : Γ ⊢[PRAAx] le b (pw (N+t+num 3) (num 20) * val p (term N e))) :
    Γ ⊢[PRAAx] dvd (pw p b) (charge N t) := by
  let k := pw (N+t+num 3) (num 20)
  refine dvd_trans_all (Common.pw_dvd_of_le p hb)
    (dvd_trans_all ?_ (factor_dvd_charge N he het))
  exact dvd_congr_left ((pw_pow p (val p (term N e)) k).eqTrans
    (congrAp2 powF (mul_comm _ _) (.eqRefl _))) (Common.pw_dvd_of_dvd k val_dvd)

theorem term_val_le_charge (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t) :
    Γ ⊢[PRAAx] le (pw (N+t+num 3) (num 20) * val p (term N e)) (val p (charge N t)) :=
  exponent_le_of_dvd hp (Common.pos_of_one_le (charge_bounds t hN).andE₁)
    (dvd_charge_of_le he het (le_refl _))

/-- The binary size of the Newton factor also bounds its valuation. -/
theorem factor_val_le (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t) :
    Γ ⊢[PRAAx] le (val p (twistFactor N e)) (pw (N+t+num 3) (num 6)) := by
  have h := factor_bounds hN he
  refine le_trans (exponent_le hp (le_trans (pw_val_le p h.andE₁)
    (le_trans h.andE₂ (pw_le_pw (pw (N+e+num 3) (num 6)) hp)))) ?_
  exact pw_le_pw _ (add_le_add_right _ (add_le_add_left N het))

/-- A single divisor of the charge and simultaneous estimates at all degrees. -/
theorem charge_valuation (t : PTm n) (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] dvd (pw p (val p (charge N t))) (charge N t) ⋏
      Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift t) ⟶
        le (pw (Syn.shift N + Syn.shift t + num 3) (num 20) *
          val (Syn.shift p) (term (Syn.shift N) (var 0)))
          (val (Syn.shift p) (charge (Syn.shift N) (Syn.shift t))) ⋏
        le (val (Syn.shift p) (twistFactor (Syn.shift N) (var 0)))
          (pw (Syn.shift N + Syn.shift t + num 3) (num 6))) := by
  refine .andI val_dvd ?_
  ipra_enter [he,het] with [hN,hp]
  exact .andI (term_val_le_charge hN hp he het) (factor_val_le hN hp he (le_of_lt het))

#print axioms dvd_charge_of_le
#print axioms term_val_le_charge
#print axioms factor_val_le
#print axioms charge_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
