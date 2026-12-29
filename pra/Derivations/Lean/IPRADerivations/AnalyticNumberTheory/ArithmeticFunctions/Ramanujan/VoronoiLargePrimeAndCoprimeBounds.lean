import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ConstructiveChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistValuationBounds

/-! # Binary ceilings, single-large-prime Voronoi forcing, and coprime-product accumulation

Extends `ConstructiveChineseRemainder.lean` and `VoronoiTwistValuationBounds.lean` with:

1. Explicit binary ceilings `termBinaryBound N t := 2^(termValBound N t)` and
   `chargeBinaryBound N t := 2^(chargeValBound N t)`, plus non-divisibility above them:
   - `subst_termBinaryBound`, `subst_chargeBinaryBound`
   - `term_pos_and_le_binaryBound`, `charge_pos_and_le_binaryBound`
   - `not_dvd_term_of_gt_binaryBound`, `not_dvd_charge_of_gt_binaryBound`
2. Single-large-prime (`k = 1`, `termBinaryBound N e < p`) unconditional Voronoi forcing:
   - `dvd_x_one_of_twistCompatible_large_prime`
   - `dvd_y_one_of_twistAgreement_large_prime`
   - `dvd_const_of_odd_power_congr_large_prime`
3. Universal LCM and coprime-product divisibility accumulation:
   - `crtLcm_dvd_of_dvd`, `mul_dvd_of_coprime_dvd`
   - `coprime_primePowers_of_ne`, `mul_primePowers_dvd_of_ne`
   - `le_termBinaryBound_of_coprime_dvd_term`, `le_chargeBinaryBound_of_coprime_dvd_charge`

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (crtLcm crtLcm_of_coprime twistCompatible subst_twistCompatible)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
  (term term_bounds charge charge_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Explicit binary ceilings for `term` and `charge`
-- ============================================================================

/-- Explicit binary upper bound `2^(termValBound N t)` for `term N e` (`1 ≤ e ≤ t`). -/
def termBinaryBound (N t : PTm n) : PTm n :=
  pw two (termValBound N t)

/-- Explicit binary upper bound `2^(chargeValBound N t)` for `charge N t`. -/
def chargeBinaryBound (N t : PTm n) : PTm n :=
  pw two (chargeValBound N t)

@[simp] theorem subst_termBinaryBound {m : ℕ} (σ : Fin n → PTm m) (N t : PTm n) :
    Syn.subst σ (termBinaryBound N t) = termBinaryBound (Syn.subst σ N) (Syn.subst σ t) := by
  simp only [termBinaryBound, pw, subst_ap2, subst_termValBound, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

@[simp] theorem subst_chargeBinaryBound {m : ℕ} (σ : Fin n → PTm m) (N t : PTm n) :
    Syn.subst σ (chargeBinaryBound N t) = chargeBinaryBound (Syn.subst σ N) (Syn.subst σ t) := by
  simp only [chargeBinaryBound, pw, subst_ap2, subst_chargeValBound, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem term_pos_and_le_binaryBound {N e t : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t) :
    Γ ⊢[PRAAx] le one (term N e) ⋏ le (term N e) (termBinaryBound N t) :=
  term_bounds hN he het

theorem charge_pos_and_le_binaryBound {N t : PTm n} (hN : Γ ⊢[PRAAx] le (num 6) N) :
    Γ ⊢[PRAAx] le one (charge N t) ⋏ le (charge N t) (chargeBinaryBound N t) :=
  charge_bounds t hN

theorem not_dvd_term_of_gt_binaryBound {N e t d : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N t) d) :
    Γ ⊢[PRAAx] neg (dvd d (term N e)) := by
  have hb := term_pos_and_le_binaryBound hN he het
  refine .impI ?_
  let Δ := dvd d (term N e) :: Γ
  have hd_le : Δ ⊢[PRAAx] le d (term N e) :=
    dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le hb.andE₁.wk)
  exact lt_irrefl d _ (lt_of_le_of_lt (le_trans hd_le hb.andE₂.wk) hgt.wk)

theorem not_dvd_charge_of_gt_binaryBound {N t d : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (hgt : Γ ⊢[PRAAx] lt (chargeBinaryBound N t) d) :
    Γ ⊢[PRAAx] neg (dvd d (charge N t)) := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  refine .impI ?_
  let Δ := dvd d (charge N t) :: Γ
  have hd_le : Δ ⊢[PRAAx] le d (charge N t) :=
    dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le hb.andE₁.wk)
  exact lt_irrefl d _ (lt_of_le_of_lt (le_trans hd_le hb.andE₂.wk) hgt.wk)

-- ============================================================================
-- Section 2: Single-large-prime (`k = 1`, `termBinaryBound N e < p`) forcing
-- ============================================================================

private theorem subst_odd_power_congr (x : ZB) (w j : PTm n) (c : ZT n) {N m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂)
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * m₁)) ⟶
      (gcd (var 0) (Syn.shift (N * m₁)) ≐ one) ⟶
      dvd (Syn.shift m₁) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * m₂)) ⟶
      (gcd (var 0) (Syn.shift (N * m₂)) ≐ one) ⟶
      dvd (Syn.shift m₂) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))) := by
  let φ : Fm PTm (n + 1) :=
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N * var 0)) ⟶
      (gcd (var 0) (Syn.shift (Syn.shift N * var 0)) ≐ one) ⟶
      dvd (Syn.shift (var 0)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (Syn.shift (two * j + one)))) *
        ⟨Syn.shift (Syn.shift c.pos), Syn.shift (Syn.shift c.neg)⟩ -
        x.val (var 0) (Syn.shift (Syn.shift w)))))
  refine eqSubst1_of_eq φ ?_ ?_ hm hcongr <;>
    (simp only [φ, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, ↓Gcd.subst_gcd,
      dvd, rem, pw, subst_ap2, ↓IntOrder.subst_zabs, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat,
      ZB.subst_val, Syn.up_zero, Syn.subst_up_shift, Syn.subst_inst_shift, Syn.subst_var,
      Syn.inst_zero, PTm.subst_mul, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
     simp only [ZT.subst, Syn.subst_up_shift, Syn.subst_inst_shift])

private theorem subst_primeZeros_level (x : ZB) (q h c w : PTm n) {N m₁ m₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂)
    (ht : Γ ⊢[PRAAx] primeZeros x q h (N * m₁) m₁ c w) :
    Γ ⊢[PRAAx] primeZeros x q h (N * m₂) m₂ c w := by
  let φ : Fm PTm (n + 1) :=
    primeZeros x (Syn.shift q) (Syn.shift h) (Syn.shift N * var 0) (var 0)
      (Syn.shift c) (Syn.shift w)
  refine eqSubst1_of_eq φ ?_ ?_ hm ht <;>
    simp only [φ, subst_primeZeros, PTm.subst_mul, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]

/-- Single-large-prime unconditional forcing for `twistCompatible`: if
`termBinaryBound N e < p` and `twistCompatible`, oddness, and `primeZeros` hold at level
`N * p`, then `p ∣ |x(1)|`. -/
theorem dvd_x_one_of_twistCompatible_large_prime (x : ZB) (w : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * p))
    (compat : Γ ⊢[PRAAx] twistCompatible x N p e w)
    (odd : Γ ⊢[PRAAx] dvd p (zabs (x.val (monus (N * p) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * p) p (multiplier N p) w)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N e) p) :
    Γ ⊢[PRAAx] dvd p (zabs (x.val one w)) := by
  refine .orE (eq_or_ne (rem (zabs (x.val one w)) p) zero) Prf.hyp0 ?_
  let Δ := neg (dvd p (zabs (x.val one w))) :: Γ
  have hp1 : Δ ⊢[PRAAx] p ≐ pw p one := (Common.pw_one p).eqSymm
  have hlev' : Δ ⊢[PRAAx] pred q ≐ h * (N * pw p one) :=
    level.wk.eqTrans (congrMul (.eqRefl h) (congrMul (.eqRefl N) hp1))
  have hcompat' : Δ ⊢[PRAAx] twistCompatible x N (pw p one) e w := by
    have hc : Δ ⊢[PRAAx] twistCompatible x N p e w := compat.wk
    ipra_rw [hp1] at hc using [subst_twistCompatible]
    exact hc
  have hodd' : Δ ⊢[PRAAx] dvd (pw p one) (zabs (x.val (monus (N * pw p one) one) w + x.val one w)) := by
    have ho : Δ ⊢[PRAAx] dvd p (zabs (x.val (monus (N * p) one) w + x.val one w)) := odd.wk
    ipra_rw [hp1] at ho using [dvd, rem, subst_ap2, IntOrder.subst_zabs, ZT.subst_add, ZB.subst_val]
    exact ho
  have htests' := subst_primeZeros_level x q h (multiplier N p) w hp1 tests.wk
  have hdvd_pow : Δ ⊢[PRAAx] dvd (pw p one) (term N e) :=
    dvd_term_of_twistCompatible_not_dvd x w one large.wk he.wk hp.wk hq.wk hh.wk
      hlev' hcompat' hodd' htests' Prf.hyp0
  have hdvd_p : Δ ⊢[PRAAx] dvd p (term N e) := dvd_congr_left (Common.pw_one p) hdvd_pow
  exact .botE _ ((not_dvd_term_of_gt_binaryBound large.wk he.wk (le_refl e) hgt.wk).impE hdvd_p)

/-- Single-large-prime unconditional forcing for `twistAgreement`: if
`termBinaryBound N e < p` and `twistAgreement`, base-level parity on `y`, and `primeZeros`
hold at level `N * p`, then `p ∣ |y(1)|`. -/
theorem dvd_y_one_of_twistAgreement_large_prime (x y : ZB) (w z : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * p))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N p e w z)
    (hpar : Γ ⊢[PRAAx] dvd p (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * p) p (multiplier N p) w)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N e) p) :
    Γ ⊢[PRAAx] dvd p (zabs (y.val one z)) := by
  refine .orE (eq_or_ne (rem (zabs (y.val one z)) p) zero) Prf.hyp0 ?_
  let Δ := neg (dvd p (zabs (y.val one z))) :: Γ
  have hp1 : Δ ⊢[PRAAx] p ≐ pw p one := (Common.pw_one p).eqSymm
  have hlev' : Δ ⊢[PRAAx] pred q ≐ h * (N * pw p one) :=
    level.wk.eqTrans (congrMul (.eqRefl h) (congrMul (.eqRefl N) hp1))
  have hagree' : Δ ⊢[PRAAx] twistAgreement x y N (pw p one) e w z := by
    have ha : Δ ⊢[PRAAx] twistAgreement x y N p e w z := agree.wk
    ipra_rw [hp1] at ha using [subst_twistAgreement]
    exact ha
  have hpar' : Δ ⊢[PRAAx] dvd (pw p one) (zabs (y.val (monus N one) z + sign e * y.val one z)) :=
    dvd_congr_left hp1 hpar.wk
  have htests' := subst_primeZeros_level x q h (multiplier N p) w hp1 tests.wk
  have hdvd_pow : Δ ⊢[PRAAx] dvd (pw p one) (term N e) :=
    dvd_term_of_twistAgreement_not_dvd x y w z one large.wk he.wk hp.wk (le_refl one)
      hq.wk hh.wk hlev' hagree' hpar' htests' Prf.hyp0
  have hdvd_p : Δ ⊢[PRAAx] dvd p (term N e) := dvd_congr_left (Common.pw_one p) hdvd_pow
  exact .botE _ ((not_dvd_term_of_gt_binaryBound large.wk he.wk (le_refl e) hgt.wk).impE hdvd_p)

/-- Single-large-prime unconditional forcing for odd-exponent constant power-twist congruences:
if `termBinaryBound N (2j+1) < p`, then `p ∣ |c|` with zero `compat` and zero `odd` hypotheses. -/
theorem dvd_const_of_odd_power_congr_large_prime (x : ZB) (w j : PTm n) (c : ZT n)
    {N p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * p))
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * p)) ⟶
      (gcd (var 0) (Syn.shift (N * p)) ≐ one) ⟶
      dvd (Syn.shift p) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * p) p (multiplier N p) w)
    (hgt : Γ ⊢[PRAAx] lt (termBinaryBound N (two * j + one)) p) :
    Γ ⊢[PRAAx] dvd p (zabs c) := by
  refine .orE (eq_or_ne (rem (zabs c) p) zero) Prf.hyp0 ?_
  let Δ := neg (dvd p (zabs c)) :: Γ
  have hp1 : Δ ⊢[PRAAx] p ≐ pw p one := (Common.pw_one p).eqSymm
  have hlev' : Δ ⊢[PRAAx] pred q ≐ h * (N * pw p one) :=
    level.wk.eqTrans (congrMul (.eqRefl h) (congrMul (.eqRefl N) hp1))
  have hcongr' := subst_odd_power_congr x w j c hp1 hcongr.wk
  have htests' := subst_primeZeros_level x q h (multiplier N p) w hp1 tests.wk
  have hdvd_pow : Δ ⊢[PRAAx] dvd (pw p one) (term N (two * j + one)) :=
    dvd_term_of_odd_power_congr x w one j c large.wk hp.wk (le_refl one) hq.wk hh.wk
      hlev' hcongr' htests' Prf.hyp0
  have hdvd_p : Δ ⊢[PRAAx] dvd p (term N (two * j + one)) := dvd_congr_left (Common.pw_one p) hdvd_pow
  exact .botE _ ((not_dvd_term_of_gt_binaryBound large.wk (le_add_left one (two * j))
    (le_refl _) hgt.wk).impE hdvd_p)

-- ============================================================================
-- Section 3: Universal LCM and coprime-product divisibility accumulation
-- ============================================================================

/-- Universal property of `crtLcm`: if `1 ≤ A`, `A ∣ X`, and `B ∣ X`, then `crtLcm A B ∣ X`. -/
theorem crtLcm_dvd_of_dvd {A B X : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hdA : Γ ⊢[PRAAx] dvd A X) (hdB : Γ ⊢[PRAAx] dvd B X) :
    Γ ⊢[PRAAx] dvd (crtLcm A B) X := by
  have hApos : Γ ⊢[PRAAx] A ≐ succ (pred A) := Common.pos_of_one_le hA
  have hgpos : Γ ⊢[PRAAx] gcd A B ≐ succ (pred (gcd A B)) :=
    Foundations.ChineseRemainder.gcd_pos (B := B) hApos
  have hg := Gcd.gcd_dvd_all (Γ := Γ) A B
  have eA : Γ ⊢[PRAAx] A ≐ gcd A B * quo A (gcd A B) := factor_of_dvd hg.andE₁
  have eB : Γ ⊢[PRAAx] B ≐ gcd A B * quo B (gcd A B) := factor_of_dvd hg.andE₂
  have eXA : Γ ⊢[PRAAx] X ≐ A * quo X A := factor_of_dvd hdA
  have eXB : Γ ⊢[PRAAx] X ≐ B * quo X B := factor_of_dvd hdB
  have hcancel : Γ ⊢[PRAAx] quo A (gcd A B) * quo X A ≐ quo B (gcd A B) * quo X B := by
    apply Common.mul_cancel_eq hgpos
    have h1 : Γ ⊢[PRAAx] (gcd A B * quo A (gcd A B)) * quo X A ≐
        (gcd A B * quo B (gcd A B)) * quo X B :=
      (congrMul eA.eqSymm (.eqRefl _)).eqTrans
        (eXA.eqSymm.eqTrans (eXB.eqTrans (congrMul eB (.eqRefl _))))
    exact (mul_assoc _ _ _).eqSymm.eqTrans (h1.eqTrans (mul_assoc _ _ _))
  have hdq : Γ ⊢[PRAAx] dvd (quo B (gcd A B)) (quo X A) :=
    Gcd.gauss (Gcd.coprime_symm (Gcd.coprime_quotients hgpos)) (dvd_of_multiple hcancel)
  have eqX : Γ ⊢[PRAAx] X ≐ crtLcm A B * quo (quo X A) (quo B (gcd A B)) := by
    unfold crtLcm
    exact eXA.eqTrans ((congrMul (.eqRefl A) (factor_of_dvd hdq)).eqTrans (mul_assoc _ _ _).eqSymm)
  exact dvd_of_multiple eqX

/-- Coprime product divisibility: if `1 ≤ A`, `gcd(A, B) = 1`, `A ∣ X`, and `B ∣ X`,
then `A * B ∣ X`. -/
theorem mul_dvd_of_coprime_dvd {A B X : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hcop : Γ ⊢[PRAAx] gcd A B ≐ one)
    (hdA : Γ ⊢[PRAAx] dvd A X) (hdB : Γ ⊢[PRAAx] dvd B X) :
    Γ ⊢[PRAAx] dvd (A * B) X :=
  dvd_congr_left (crtLcm_of_coprime hcop) (crtLcm_dvd_of_dvd hA hdA hdB)

/-- Powers of distinct primes are coprime. -/
theorem coprime_primePowers_of_ne {p₁ p₂ k₁ k₂ : PTm n}
    (hp₁ : Γ ⊢[PRAAx] prime p₁) (hp₂ : Γ ⊢[PRAAx] prime p₂)
    (hne : Γ ⊢[PRAAx] neg (p₁ ≐ p₂)) :
    Γ ⊢[PRAAx] gcd (pw p₁ k₁) (pw p₂ k₂) ≐ one :=
  coprime_pow_right (coprime_pow_left (Gcd.gcd_distinct_primes hp₁ hp₂ hne) k₁) k₂

/-- Distinct prime powers dividing `X` have product dividing `X`. -/
theorem mul_primePowers_dvd_of_ne {p₁ p₂ k₁ k₂ X : PTm n}
    (hp₁ : Γ ⊢[PRAAx] prime p₁) (hp₂ : Γ ⊢[PRAAx] prime p₂)
    (hne : Γ ⊢[PRAAx] neg (p₁ ≐ p₂))
    (hd₁ : Γ ⊢[PRAAx] dvd (pw p₁ k₁) X) (hd₂ : Γ ⊢[PRAAx] dvd (pw p₂ k₂) X) :
    Γ ⊢[PRAAx] dvd (pw p₁ k₁ * pw p₂ k₂) X :=
  mul_dvd_of_coprime_dvd
    (pw_one_le (le_trans Common.one_le_two hp₁.andE₁) k₁)
    (coprime_primePowers_of_ne hp₁ hp₂ hne) hd₁ hd₂

/-- Coprime divisors of `term N e` have product bounded by `termBinaryBound N t`. -/
theorem le_termBinaryBound_of_coprime_dvd_term {N e t A B : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t)
    (hA : Γ ⊢[PRAAx] le one A) (hcop : Γ ⊢[PRAAx] gcd A B ≐ one)
    (hdA : Γ ⊢[PRAAx] dvd A (term N e)) (hdB : Γ ⊢[PRAAx] dvd B (term N e)) :
    Γ ⊢[PRAAx] le (A * B) (termBinaryBound N t) := by
  have hb := term_pos_and_le_binaryBound hN he het
  exact le_trans (dvd_le_of_pos (mul_dvd_of_coprime_dvd hA hcop hdA hdB)
    (Common.pos_of_one_le hb.andE₁)) hb.andE₂

/-- Coprime divisors of `charge N t` have product bounded by `chargeBinaryBound N t`. -/
theorem le_chargeBinaryBound_of_coprime_dvd_charge {N t A B : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 6) N)
    (hA : Γ ⊢[PRAAx] le one A) (hcop : Γ ⊢[PRAAx] gcd A B ≐ one)
    (hdA : Γ ⊢[PRAAx] dvd A (charge N t)) (hdB : Γ ⊢[PRAAx] dvd B (charge N t)) :
    Γ ⊢[PRAAx] le (A * B) (chargeBinaryBound N t) := by
  have hb := charge_pos_and_le_binaryBound (t := t) hN
  exact le_trans (dvd_le_of_pos (mul_dvd_of_coprime_dvd hA hcop hdA hdB)
    (Common.pos_of_one_le hb.andE₁)) hb.andE₂

#print axioms subst_termBinaryBound
#print axioms subst_chargeBinaryBound
#print axioms term_pos_and_le_binaryBound
#print axioms charge_pos_and_le_binaryBound
#print axioms not_dvd_term_of_gt_binaryBound
#print axioms not_dvd_charge_of_gt_binaryBound
#print axioms dvd_x_one_of_twistCompatible_large_prime
#print axioms dvd_y_one_of_twistAgreement_large_prime
#print axioms dvd_const_of_odd_power_congr_large_prime
#print axioms crtLcm_dvd_of_dvd
#print axioms mul_dvd_of_coprime_dvd
#print axioms coprime_primePowers_of_ne
#print axioms mul_primePowers_dvd_of_ne
#print axioms le_termBinaryBound_of_coprime_dvd_term
#print axioms le_chargeBinaryBound_of_coprime_dvd_charge

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
