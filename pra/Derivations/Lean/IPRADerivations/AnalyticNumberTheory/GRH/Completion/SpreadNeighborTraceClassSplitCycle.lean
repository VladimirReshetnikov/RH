import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGeometric
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace

/-! Evaluate every divisor cycle of the split root. The output is the same exact natural amount used in the Möbius formula for the integral trace. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open TerminalVacuumRamanujanCycle (amount)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
variable {d F : PTm n}

theorem periodic (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (i : PTm n) :
    Γ ⊢[PRAAx] rem (wave p q i) (p*p) ≐ rem (wave p q (rem i q)) (p*p) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have v := Common.pos_of_one_le (Common.one_le_mul p p u u)
  have e := (Order.pw_rem_congr v (period hp hq ap) (quo i q)).eqTrans
    (congrAp2 remF (Order.pw_one_base _) (.eqRefl _))
  unfold wave at *
  have a : Γ ⊢[PRAAx] pw (root p q) i ≐ pw (root p q) (q*quo i q+rem i q) :=
    congrAp2 powF (div_mod_at (Common.pos_of_one_le hq)).andE₁ (.eqRefl _)
  ipra_rw [a,pw_add,← pw_pow]
  exact (rem_mul_congr_both v e (.eqRefl _)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))

theorem divisor_cycle (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (h : Γ ⊢[PRAAx] q ≐ d*F) (k : PTm n) :
    Γ ⊢[PRAAx] rem (series (wave p q (d*k)) F) (p*p) ≐ rem (amount F k) (p*p) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have v := Common.pos_of_one_le (Common.one_le_mul p p u u)
  have e := (congrAp2 remF (.eqRefl (d*k)) h).eqTrans (Division.rem_scale d k F)
  have w := periodic hp hq ap (d*k)
  ipra_rw [e] at w using [subst_wave]
  refine (series_same v w F).eqTrans ?_
  unfold amount
  ipra_cases (eq_or_ne (rem k F) zero) as [b,a] with [hp,hq,ap,hd,hF,h]
  · ipra_rw [eqb_of_eq b,b,mul_zero,Common.mul_one_right] using [subst_wave,subst_series]
    unfold wave
    ipra_rw [pw_zero,series_one] using [subst_series]
  ipra_rw [eqb_of_ne a,mul_zero]
  exact (divisor_base hp hq ap hd h (div_mod_at (Common.pos_of_one_le hF)).andE₂ a).eqTrans
    (Euler.rem_small (by ipra_le! with [hp.andE₁]) (by ipra_le! with [hp.andE₁])).eqSymm

#print axioms periodic
#print axioms divisor_cycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
