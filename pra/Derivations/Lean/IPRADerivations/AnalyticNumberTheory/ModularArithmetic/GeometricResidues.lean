import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.DiophantineNumberTheory.ConicGcd

/-! # Finite geometric sums modulo a natural number

The recurrence moving the first summand to the front also gives
telescoping. Modulo a prime square a nontrivial root of unity gives
zero when the difference from one is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ConicGcd (dvd_of_coprime_pair)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q x y : PTm n}

def powers : PTm 2 := pw (var 1) (var 0)

def series (x q : PTm n) := ap2 (sumF powers) q x
ipra_subst series

theorem series_succ (x q : PTm n) : Γ ⊢[PRAAx] series x (succ q) ≐ series x q + pw x q := by
  have r := sum_succ' (Γ := Γ) powers q x
  simpa [series,powers,inst2,pw] using r

theorem series_front (x q : PTm n) :
    Γ ⊢[PRAAx] series x (succ q) ≐ x*series x q + one :=
  GeometricSum.sum_pow_succ x q

theorem telescoping (x q : PTm n) :
    Γ ⊢[PRAAx] x*series x q + one ≐ series x q + pw x q :=
  (series_front x q).eqSymm.eqTrans (series_succ x q)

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

theorem cop_square (hp : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] le one x)
    (hn : Γ ⊢[PRAAx] neg (rem x p ≐ zero)) :
    Γ ⊢[PRAAx] gcd x (p*p) ≐ one :=
  let u := Common.pos_of_one_le hx
  let c := gcd_comm_one u (gcd_prime hp hn)
  coprime_mul u c c

theorem gap (hp : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] le one x)
    (hn : Γ ⊢[PRAAx] neg (rem x p ≐ rem one p)) :
    Γ ⊢[PRAAx] gcd (monus x one) (p*p) ≐ one := by
  have e := eq_add_of_le hx
  have nz : Γ ⊢[PRAAx] neg (rem (monus x one) p ≐ zero) := by
    have u := prime_eq_succ_pred hp
    refine .impI (hn.wk.impE ?_)
    exact (congrAp2 remF (e.wk.eqTrans (congrAdd (.eqRefl _) (eq_of_dvd' u.wk .hyp0)))
      (.eqRefl _)).eqTrans (Division.div_mod_add_mul u.wk).andE₂
  have pos : Γ ⊢[PRAAx] le one (monus x one) := by
    apply OrderTactics.one_le_of_ne_zero
    exact .impI (nz.wk.impE ((congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans
      (Euler.rem_small hp.andE₁.wk (le_trans Common.one_le_two hp.andE₁.wk))))
  exact cop_square hp pos nz

theorem vanishing (hp : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] le one x)
    (hn : Γ ⊢[PRAAx] neg (rem x p ≐ rem one p))
    (h : Γ ⊢[PRAAx] rem (pw x q) (p*p) ≐ rem one (p*p)) :
    Γ ⊢[PRAAx] rem (series x q) (p*p) ≐ zero := by
  have hp₂ : Γ ⊢[PRAAx] le two (p*p) := by ipra_le! with [hp.andE₁]
  have u := Common.pos_of_two_le hp₂
  have d := (div_mod_at (x := pw x q) u).andE₁.eqTrans
    (congrAdd (.eqRefl _) (h.eqTrans (Euler.rem_small hp₂ hp₂)))
  have a : Γ ⊢[PRAAx] series x q*monus x one ≐ (p*p)*quo (pw x q) (p*p) := by
    ipra_lc natEq (telescoping x q) + natEq d - 𝔞 (series x q)*natEq (eq_add_of_le hx)
  exact dvd_of_coprime_pair u (dvd_of_eq' u a) (dvd_of_eq' u (mul_comm _ _)) (gap hp hx hn)

#print axioms series_succ
#print axioms series_front
#print axioms telescoping
#print axioms series_same
#print axioms series_one
#print axioms cop_square
#print axioms gap
#print axioms vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
