import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRoot
import IPRADerivations.DiophantineNumberTheory.ConicGcd

/-! A geometric sum modulo p² vanishes when its ratio has period dividing q and is separated from one modulo p. This cancellation does not require division in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ConicGcd (dvd_of_coprime_pair)

def powers : PTm 2 := pw (var 1) (var 0)

def series (x q : PTm n) := ap2 (sumF powers) q x
ipra_subst series

theorem series_succ (x q : PTm n) : Γ ⊢[PRAAx] series x (succ q) ≐ series x q + pw x q := by
  have r := sum_succ' (Γ := Γ) powers q x
  simpa [series,powers,inst2,pw] using r

theorem telescoping (x q : PTm n) :
    Γ ⊢[PRAAx] x*series x q + one ≐ series x q + pw x q := by
  ipra_induct q using [subst_series]
  · unfold series
    ipra_rw [sum_zero,pw_zero]
    ipra_ring
  · ipra_step [ih] using [subst_series]
    ipra_rw [series_succ,pw_succ]
    ipra_lc natEq ih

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

#print axioms vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
