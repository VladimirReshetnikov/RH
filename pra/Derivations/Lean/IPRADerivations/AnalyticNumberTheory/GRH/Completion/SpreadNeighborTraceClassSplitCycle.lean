import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGeometric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanCycle

/-! Evaluate every divisor cycle of the split root. The output is the same exact natural amount used in the Möbius formula for the integral trace. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open TerminalVacuumRamanujanCycle (amount)
open RetainedCyclicCharacter (scaled_remainder)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
variable {d F : PTm n}

theorem series_same (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h : Γ ⊢[PRAAx] rem x q ≐ rem y q) (k : PTm n) :
    Γ ⊢[PRAAx] rem (series x k) q ≐ rem (series y k) q := by
  ipra_induct k using [subst_series]
  · unfold series
    ipra_rw [sum_zero,sum_zero]
  · ipra_step [ih] with [hq,h] using [subst_series]
    ipra_rw [series_succ,series_succ]
    exact rem_add_congr hq ih (Order.pw_rem_congr hq h _)

theorem series_one (k : PTm n) : Γ ⊢[PRAAx] series one k ≐ k := by
  ipra_induct k using [subst_series]
  · exact sum_zero _ _
  · ipra_step [ih] using [subst_series]
    ipra_rw [series_succ,Order.pw_one_base,ih]
    ipra_ring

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

theorem divisor_base (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] q ≐ d*F) (hi : Γ ⊢[PRAAx] lt i F)
    (nz : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] rem (series (wave p q (d*i)) F) (p*p) ≐ zero := by
  have u := le_trans Common.one_le_two hp.andE₁
  have v := Common.pos_of_one_le (Common.one_le_mul p p u u)
  have a := lt_congr (.eqRefl _) h.eqSymm (Order.mul_lt_mul_left hd hi)
  have g := OrderTactics.one_le_of_ne_zero (generator_spec hp).andE₂
  have z := pw_one_le (pw_one_le (pw_one_le g p) (stride p q)) (d*i)
  refine vanishing hp z ?_ ?_
  · refine .impI (nz.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hd.wk) ?_))
    refine (distinct hp.wk hq.wk ap.wk a.wk (i := d*i) (j := zero) hq.wk ?_).eqTrans (mul_zero _).eqSymm
    exact Prf.hyp0.eqTrans (congrAp2 remF (pw_zero _).eqSymm (.eqRefl _))
  · unfold wave
    have l : Γ ⊢[PRAAx] d*i*F ≐ q*i := by ipra_lc -𝔞 i*natEq h
    ipra_rw [pw_pow,l,← pw_pow]
    exact (Order.pw_rem_congr v (period hp hq ap) i).eqTrans (congrAp2 remF (Order.pw_one_base _) (.eqRefl _))

theorem divisor_cycle (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p q ≐ one) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (h : Γ ⊢[PRAAx] q ≐ d*F) (k : PTm n) :
    Γ ⊢[PRAAx] rem (series (wave p q (d*k)) F) (p*p) ≐ rem (amount F k) (p*p) := by
  have u := le_trans Common.one_le_two hp.andE₁
  have v := Common.pos_of_one_le (Common.one_le_mul p p u u)
  have e := (congrAp2 remF (.eqRefl (d*k)) (h.eqTrans (mul_comm _ _))).eqTrans (scaled_remainder F d k hF hd)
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
