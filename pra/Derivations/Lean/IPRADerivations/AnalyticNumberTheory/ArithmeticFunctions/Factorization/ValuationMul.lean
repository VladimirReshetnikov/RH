import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Combinatorics.BinomialIdentities

/-!
# Uniqueness and additivity of the `p`-adic valuation

Reusable infrastructure for `lem:legendre` and `thm:valuation` of
`catalan_numbers_ipra_2026-11-16` and for the factorization packets. For `p ≥ 2` and `m ≥ 1`, the
valuation `v_p(m) = val p m` of `AnalyticNumberTheory/ArithmeticFunctions/Factorization/Valuation` satisfies:

* `val_unique`: if `m = p^e c` with `p ∤ c`, then `v_p(m) = e`;
* `val_one`: `v_p(1) = 0`;
* `val_mul` (for a prime `p`): `v_p(a b) = v_p(a) + v_p(b)` for `a, b ≥ 1`, using Euclid's lemma on
  the cofactors;
* `val_fact_succ`: `v_p((m + 1)!) = v_p(m!) + v_p(m + 1)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_val_pos)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias p_pos := Common.pos_of_two_le

/-! ## Uniqueness -/

section Unique

variable {p m e c : PTm n}

/-- A cofactor not divisible by `p` already forces the input to be nonzero. -/
theorem val_unique_all (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] m ≐ pw p e * c)
    (hc : Γ ⊢[PRAAx] neg (dvd p c)) : Γ ⊢[PRAAx] val p m ≐ e := by
  refine (Valuation.exact_of_dvd_not_dvd hp (dvd_of_multiple h) (.impI ?_)).andE₂
  refine .impE hc.wk (dvd_of_multiple (k := quo m (pw p (succ e))) ?_)
  refine Common.mul_cancel_eq (Common.pos_pw (p_pos hp.wk) e) ?_
  exact h.wk.eqSymm.eqTrans ((factor_of_dvd Prf.hyp0).eqTrans
    ((congrMul (pw_succ p e) (.eqRefl _)).eqTrans (mul_assoc _ _ _)))

/-- `e < v_p(m)` is impossible: it would make `p ∣ c`. -/
theorem not_lt_val (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] m ≐ pw p e * c) (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hlt : Γ ⊢[PRAAx] lt e (val p m)) : Γ ⊢[PRAAx] le (val p m) e :=
  let _ := hlt
  le_congr (.eqRefl _) (val_unique_all hp h hc) (le_refl _)

/-- `v_p(m) < e` is impossible: it would make `p^{v+1} ∣ m`. -/
theorem not_val_lt (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] m ≐ pw p e * c)
    (hlt : Γ ⊢[PRAAx] lt (val p m) e) : Γ ⊢[PRAAx] le e (val p m) :=
  let _ := hlt
  Valuation.exponent_le_of_dvd hp hm (dvd_of_multiple h)

/-- `m = p^e c` with `p ∤ c` gives `v_p(m) = e`. -/
theorem val_unique (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] m ≐ pw p e * c)
    (hc : Γ ⊢[PRAAx] neg (dvd p c)) : Γ ⊢[PRAAx] val p m ≐ e :=
  let _ := hm
  val_unique_all hp h hc

end Unique

alias not_dvd_one := Common.not_dvd_one

/-- An input not divisible by the valuation base has valuation zero. -/
theorem val_zero_of_not_dvd {p m : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] neg (dvd p m)) :
    Γ ⊢[PRAAx] val p m ≐ zero :=
  val_unique hp hm (c := m) ((one_mul _).eqSymm.eqTrans (congrMul (pw_zero _).eqSymm (.eqRefl _))) h

/-- `v_p(1) = 0`. -/
theorem val_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] val p one ≐ zero :=
  val_zero_of_not_dvd hp Common.one_pos (not_dvd_one hp)

theorem val_congr (p : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m') : Γ ⊢[PRAAx] val p m ≐ val p m' :=
  congrAp2 _ (congrSucc h) (LeanProofs.IPRA.congrPairT (.eqRefl p) h)

/-- The valuation reads the exponent of any power of its base. -/
theorem val_pw {p : PTm n} (j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] val p (pw p j) ≐ j :=
  val_unique_all hp (Common.mul_one_right' _) (not_dvd_one hp)

/-- Every divisor of a prime power is itself a power of that prime. -/
theorem divisor_of_power {p d j : PTm n} (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] dvd d (pw p j)) :
    Γ ⊢[PRAAx] d ≐ pw p (val p d) ⋏ le (val p d) j := by
  have pos := Common.pos_pw (p_pos hp.andE₁) j
  have hd := pos_of_eq_mul pos ((factor_of_dvd h).eqTrans (mul_comm _ _))
  have split := Valuation.cof_eq (m := d) hp.andE₁
  have hc := dvd_trans_all (dvd_of_multiple (split.eqTrans (mul_comm _ _))) h
  have cop := gcd_prime hp (Valuation.cof_not_dvd hp.andE₁ hd)
  have unit := (Gcd.gcd_of_dvd hc).eqSymm.eqTrans
    (DiophantineNumberTheory.Coprime.coprime_pow_left cop j)
  have power := split.eqTrans ((congrMul (.eqRefl _) unit).eqTrans (Common.mul_one_right _))
  exact .andI power (le_congr (.eqRefl _) (val_pw j hp.andE₁)
    (Valuation.exponent_le_of_dvd hp.andE₁ pos (dvd_congr_left power h)))

/-! ## Additivity -/

/-- `v_p(a b) = v_p(a) + v_p(b)` for a prime `p` and `a, b ≥ 1`. -/
theorem val_mul {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) : Γ ⊢[PRAAx] val p (a * b) ≐ val p a + val p b := by
  have h2 : Γ ⊢[PRAAx] le two p := Prf.andE₁ hp
  have ca := cof_eq (m := a) h2; have cb := cof_eq (m := b) h2
  refine val_unique_all h2 (c := quo a (pw p (val p a)) * quo b (pw p (val p b))) ?_ ?_
  · refine (congrMul ca cb).eqTrans (.eqTrans ?_ (congrMul (pw_add _ _ _).eqSymm (.eqRefl _)))
    ipra_ring
  · refine .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) ?_ ?_)
    · exact .impE (cof_not_dvd h2.wk.wk ha.wk.wk) Prf.hyp0
    · exact .impE (cof_not_dvd h2.wk.wk hb.wk.wk) Prf.hyp0

/-- Removing a positive factor costs at most its valuation in the exponent. -/
theorem cancel_factor {p k v d x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le (val p d) v)
    (h : Γ ⊢[PRAAx] dvd (pw p (k + v)) (x * d)) : Γ ⊢[PRAAx] dvd (pw p k) x := by
  refine .orE (zero_or_succ x) (dvd_congr Prf.hyp0.eqSymm (rem_zero _)) ?_
  have hx : (x ≐ succ (pred x)) :: Γ ⊢[PRAAx] x ≐ succ (pred x) := Prf.hyp0
  have pos := Common.pos_of_one_le hd
  have bound := Valuation.exponent_le_of_dvd hp.andE₁.wk (Common.pos_mul hx pos.wk) h.wk
  have sum := le_congr (.eqRefl _) (val_mul hp.wk hx pos.wk) bound
  exact Valuation.dvd_of_exponent_le (le_of_add_le_add_right (le_trans (add_le_add_left k hv.wk) sum))

/-- An in-range binomial coefficient is positive. -/
theorem binom_pos {N K : PTm n} (h : Γ ⊢[PRAAx] le K N) :
    Γ ⊢[PRAAx] binom N K ≐ succ (pred (binom N K)) :=
  pos_of_eq_mul (Primes.fact_pos N) (binom_eq h)

/-- Read the valuation of a factorization of a factorial with two factorial factors. -/
theorem val_fact_factor {p N K L c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] fact N ≐ (fact K * fact L) * c) :
    Γ ⊢[PRAAx] val p (fact N) ≐ (val p (fact K) + val p (fact L)) + val p c := by
  have hK := Primes.fact_pos (Γ := Γ) K
  have hL := Primes.fact_pos (Γ := Γ) L
  have hc := pos_of_eq_mul (Primes.fact_pos N) h
  exact (val_congr p h).eqTrans ((val_mul hp (Common.pos_mul hK hL) hc).eqTrans
    (congrAdd (val_mul hp hK hL) (.eqRefl _)))

/-- The factorial valuation splits into the two lower factorials and the binomial coefficient. -/
theorem val_binom_factorials {p N K : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le K N) :
    Γ ⊢[PRAAx] val p (fact N) ≐
      (val p (fact K) + val p (fact (monus N K))) + val p (binom N K) :=
  val_fact_factor hp (binom_eq h)

/-- `v_p((m + 1)!) = v_p(m!) + v_p(m + 1)`. -/
theorem val_fact_succ {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (m : PTm n) :
    Γ ⊢[PRAAx] val p (fact (succ m)) ≐ val p (fact m) + val p (succ m) :=
  (val_congr p (fact_succ _ _)).eqTrans
    (val_mul hp (Primes.fact_pos m) (Common.succ_pos m))

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

export_ipra AnalyticNumberTheory.ValuationMul (p_pos val_congr val_mul val_unique)
