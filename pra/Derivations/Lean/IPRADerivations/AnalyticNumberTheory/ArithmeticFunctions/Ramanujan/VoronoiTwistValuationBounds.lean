import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistScale
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistAgreementDivisibility

/-! # Valuation ceilings and above-threshold divisibility forcing for Voronoi twists

Combines the Newton twist binary-size estimates (`NewtonTwistBound`,
`NewtonTwistProduct`, `NewtonTwistScale`, `NewtonTwistValuation`) with the
Voronoi twist divisibility theorems (`VoronoiTwistCompatibleImage`,
`VoronoiTwistAgreementDivisibility`) to derive:

1. Explicit `p`-adic valuation upper bounds `termValBound N t` and
   `chargeValBound N t` for `term N e` and `charge N t`, plus the scaled
   bound `charge_val_le_at_scale`.
2. Exponent upper bounds from `p^k ∣ term N e` and `p^k ∣ charge N t`, and the
   amplified lower bound `charge_val_lower_of_dvd_term`.
3. Voronoi valuation ceilings: if a twist congruence holds mod `p^k` with
   `primeZeros` and `p` does not divide the unit/constant value at `1`, then
   `k ≤ termValBound N e` (and `((N + t_hor + 3)^20) * k ≤ val p (charge N t_hor)`).
4. Constructive above-threshold forcing: whenever `termValBound N e < k`,
   `p` is forced to divide `|x(1)|`, `|y(1)|`, or `|c|` respectively.

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (twistCompatible)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
  (term term_bounds charge charge_bounds charge_at_scale term_val_le_charge dvd_charge_of_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_val_le exponent_le_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Explicit valuation ceilings for `term` and `charge`
-- ============================================================================

/-- Uniform `p`-adic valuation upper bound for `term N e` with `1 ≤ e ≤ t`. -/
def termValBound (N t : PTm n) : PTm n :=
  num 4 * pw (N + t + num 3) (num 6)

/-- Uniform `p`-adic valuation upper bound for `charge N t`. -/
def chargeValBound (N t : PTm n) : PTm n :=
  num 4 * pw (N + t + num 3) (num 27)

@[simp] theorem subst_termValBound {m : ℕ} (σ : Fin n → PTm m) (N t : PTm n) :
    Syn.subst σ (termValBound N t) = termValBound (Syn.subst σ N) (Syn.subst σ t) := by
  simp only [termValBound, pw, subst_ap2, PTm.subst_mul, PTm.subst_add, PTm.subst_num]

@[simp] theorem subst_chargeValBound {m : ℕ} (σ : Fin n → PTm m) (N t : PTm n) :
    Syn.subst σ (chargeValBound N t) = chargeValBound (Syn.subst σ N) (Syn.subst σ t) := by
  simp only [chargeValBound, pw, subst_ap2, PTm.subst_mul, PTm.subst_add, PTm.subst_num]

theorem term_val_le_of_le {N e t p : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t) :
    Γ ⊢[PRAAx] le (val p (term N e)) (termValBound N t) := by
  have hb := term_bounds hN he het
  exact exponent_le hp (le_trans (pw_val_le p hb.andE₁)
    (le_trans hb.andE₂ (pw_le_pw (termValBound N t) hp)))

theorem term_val_le {N e p : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le (val p (term N e)) (termValBound N e) :=
  term_val_le_of_le hN hp he (le_refl e)

theorem charge_val_le {N t p : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (val p (charge N t)) (chargeValBound N t) := by
  have hb := charge_bounds t hN
  exact exponent_le hp (le_trans (pw_val_le p hb.andE₁)
    (le_trans hb.andE₂ (pw_le_pw (chargeValBound N t) hp)))

theorem charge_val_le_at_scale {N t x a b p : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hx : Γ ⊢[PRAAx] le (num 4) x)
    (small : Γ ⊢[PRAAx] le N (pw x a)) (count : Γ ⊢[PRAAx] le t (pw x a))
    (room : Γ ⊢[PRAAx] le (succ (succ a * num 27)) b) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (val p (charge N t)) (pw x b) := by
  have hb := charge_at_scale hN hx small count room
  exact exponent_le hp (le_trans (pw_val_le p hb.andE₁)
    (le_trans hb.andE₂ (pw_le_pw (pw x b) hp)))

theorem exponent_le_of_dvd_term {N e t p k : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (term N e)) :
    Γ ⊢[PRAAx] le k (termValBound N t) :=
  le_trans
    (exponent_le_of_dvd hp (Common.pos_of_one_le (term_bounds hN he het).andE₁) hdvd)
    (term_val_le_of_le hN hp he het)

theorem exponent_le_of_dvd_charge {N t p k : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (charge N t)) :
    Γ ⊢[PRAAx] le k (chargeValBound N t) :=
  le_trans
    (exponent_le_of_dvd hp (Common.pos_of_one_le (charge_bounds t hN).andE₁) hdvd)
    (charge_val_le hN hp)

theorem charge_val_lower_of_dvd_term {N e t p k : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (term N e)) :
    Γ ⊢[PRAAx] le (pw (N + t + num 3) (num 20) * k) (val p (charge N t)) :=
  le_trans
    (mul_le_mul_left _
      (exponent_le_of_dvd hp (Common.pos_of_one_le (term_bounds hN he (le_of_lt het)).andE₁) hdvd))
    (term_val_le_charge hN hp he het)

-- ============================================================================
-- Section 2: Voronoi twist valuation ceilings
-- ============================================================================

/-- If `x` is twist-compatible and odd mod `p^k`, passes `primeZeros`, and `p ∤ |x(1)|`,
then `k ≤ termValBound N e`. -/
theorem exponent_le_of_twistCompatible_not_dvd (x : ZB) (w k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (x.val one w)))) :
    Γ ⊢[PRAAx] le k (termValBound N e) :=
  exponent_le_of_dvd_term large hp.andE₁ he (le_refl e)
    (dvd_term_of_twistCompatible_not_dvd x w k large he hp hq hh level compat odd tests hnd)

/-- If `twistAgreement` holds mod `p^k` with base-level parity on `y`, `primeZeros`,
and `p ∤ |y(1)|`, then `k ≤ termValBound N e` (for all `k`, including `k = 0`). -/
theorem exponent_le_of_twistAgreement_not_dvd (x y : ZB) (w z k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (y.val one z)))) :
    Γ ⊢[PRAAx] le k (termValBound N e) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have hk : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx] le one k :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
    exact exponent_le_of_dvd_term large.wk hp.andE₁.wk he.wk (le_refl e)
      (dvd_term_of_twistAgreement_not_dvd x y w z k large.wk he.wk hp.wk hk hq.wk hh.wk
        level.wk agree.wk hpar.wk tests.wk hnd.wk)

/-- Amplified `charge` valuation lower bound under `twistAgreement`, base-level parity on `y`,
`primeZeros`, and `p ∤ |y(1)|` (for all `k` and `e < t_hor`). -/
theorem charge_val_lower_of_twistAgreement_not_dvd (x y : ZB) (w z k : PTm n) {N e t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (y.val one z)))) :
    Γ ⊢[PRAAx] le (pw (N + t_hor + num 3) (num 20) * k) (val p (charge N t_hor)) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact le_congr ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)
  · have hk : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx] le one k :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
    exact charge_val_lower_of_dvd_term large.wk hp.andE₁.wk he.wk het.wk
      (dvd_term_of_twistAgreement_not_dvd x y w z k large.wk he.wk hp.wk hk hq.wk hh.wk
        level.wk agree.wk hpar.wk tests.wk hnd.wk)

/-- Odd-exponent constant power-twist valuation ceiling with zero `compat` and zero `odd`
hypotheses (for all `k`, including `k = 0`). -/
theorem exponent_le_of_odd_power_congr (x : ZB) (w k j : PTm n) (c : ZT n) {N p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs c))) :
    Γ ⊢[PRAAx] le k (termValBound N (two * j + one)) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have hk : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx] le one k :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
    have hcongr' : ((k ≐ succ (pred k)) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))) := hcongr.wk
    exact exponent_le_of_dvd_term large.wk hp.andE₁.wk (le_add_left one (two * j)) (le_refl _)
      (dvd_term_of_odd_power_congr x w k j c large.wk hp.wk hk hq.wk hh.wk level.wk hcongr'
        tests.wk hnd.wk)

-- ============================================================================
-- Section 3: Constructive above-threshold divisibility forcing
-- ============================================================================

/-- Whenever `termValBound N e < k`, twist compatibility, oddness, and `primeZeros`
force `p ∣ |x(1)|`. -/
theorem dvd_x_one_of_twistCompatible_above_bound (x : ZB) (w k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (habove : Γ ⊢[PRAAx] lt (termValBound N e) k) :
    Γ ⊢[PRAAx] dvd p (zabs (x.val one w)) := by
  refine .orE (eq_or_ne (rem (zabs (x.val one w)) p) zero) Prf.hyp0 ?_
  have hle := exponent_le_of_twistCompatible_not_dvd x w k large.wk he.wk hp.wk hq.wk hh.wk
    level.wk compat.wk odd.wk tests.wk Prf.hyp0
  exact .botE _ (lt_irrefl k _ (lt_of_le_of_lt hle habove.wk))

/-- Whenever `termValBound N e < k`, `twistAgreement`, base-level parity on `y`,
and `primeZeros` force `p ∣ |y(1)|`. -/
theorem dvd_y_one_of_twistAgreement_above_bound (x y : ZB) (w z k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (habove : Γ ⊢[PRAAx] lt (termValBound N e) k) :
    Γ ⊢[PRAAx] dvd p (zabs (y.val one z)) := by
  refine .orE (eq_or_ne (rem (zabs (y.val one z)) p) zero) Prf.hyp0 ?_
  have hle := exponent_le_of_twistAgreement_not_dvd x y w z k large.wk he.wk hp.wk hq.wk hh.wk
    level.wk agree.wk hpar.wk tests.wk Prf.hyp0
  exact .botE _ (lt_irrefl k _ (lt_of_le_of_lt hle habove.wk))

/-- Whenever `termValBound N (2j+1) < k`, an odd-exponent constant power-twist congruence
and `primeZeros` force `p ∣ |c|`, with zero `compat` and zero `odd` hypotheses. -/
theorem dvd_const_of_odd_power_congr_above_bound (x : ZB) (w k j : PTm n) (c : ZT n)
    {N p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (habove : Γ ⊢[PRAAx] lt (termValBound N (two * j + one)) k) :
    Γ ⊢[PRAAx] dvd p (zabs c) := by
  refine .orE (eq_or_ne (rem (zabs c) p) zero) Prf.hyp0 ?_
  have hcongr' : (neg (dvd p (zabs c)) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))) := hcongr.wk
  have hle := exponent_le_of_odd_power_congr x w k j c large.wk hp.wk hq.wk hh.wk
    level.wk hcongr' tests.wk Prf.hyp0
  exact .botE _ (lt_irrefl k _ (lt_of_le_of_lt hle habove.wk))

#print axioms subst_termValBound
#print axioms subst_chargeValBound
#print axioms term_val_le_of_le
#print axioms term_val_le
#print axioms charge_val_le
#print axioms charge_val_le_at_scale
#print axioms exponent_le_of_dvd_term
#print axioms exponent_le_of_dvd_charge
#print axioms charge_val_lower_of_dvd_term
#print axioms exponent_le_of_twistCompatible_not_dvd
#print axioms exponent_le_of_twistAgreement_not_dvd
#print axioms charge_val_lower_of_twistAgreement_not_dvd
#print axioms exponent_le_of_odd_power_congr
#print axioms dvd_x_one_of_twistCompatible_above_bound
#print axioms dvd_y_one_of_twistAgreement_above_bound
#print axioms dvd_const_of_odd_power_congr_above_bound

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
