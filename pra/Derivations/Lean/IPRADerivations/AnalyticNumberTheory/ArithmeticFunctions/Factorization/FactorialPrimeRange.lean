import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SumTactics

/-! # Bounding the prime divisors of products and ratios

A positive integer all of whose prime divisors are below N divides
a power of (N−1)!. For a quotient only the excess valuations in
the numerator need to be supported. The numerator itself gives a
uniform exponent for this factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_self')
open BinomialLcm (dvd_of_all_val_le)
open FactorVector (subst_val subst_dvd val_le)
open Fermat (subst_prime)
open Primes (prime fact_pos)
open Valuation (val prime_of_isP)
open ValuationAdd (le_val_of_dvd val_mono)
open ValuationMul (val_mul val_zero_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D m k N : PTm n}

def below (A N : PTm n) := Fm.all (prime (var 0) ⟶ le (Syn.shift N) (var 0) ⟶
  neg (dvd (var 0) (Syn.shift A)))

def ratioBelow (A B N : PTm n) := Fm.all (prime (var 0) ⟶ le (Syn.shift N) (var 0) ⟶
  le (val (var 0) (Syn.shift A)) (val (var 0) (Syn.shift B)))

ipra_subst below [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_dvd]
ipra_subst ratioBelow [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_val]

theorem below_of_lt (ha : Γ ⊢[PRAAx] le one A) (h : Γ ⊢[PRAAx] lt A N) :
    Γ ⊢[PRAAx] below A N := by
  unfold below
  ipra_enter [_hp,hn] with [ha,h]
  exact ModularArithmetic.not_dvd_of_lt ha (le_trans h hn)

theorem below_mul (ha : Γ ⊢[PRAAx] below A N) (hb : Γ ⊢[PRAAx] below B N) :
    Γ ⊢[PRAAx] below (A*B) N := by
  unfold below
  ipra_enter [hp,hn]
  exact ModularArithmetic.prime_not_dvd_mul hp
    ((ha.allOpen.wk.wk.impE hp).impE hn) ((hb.allOpen.wk.wk.impE hp).impE hn)

theorem below_pow (k : PTm n) (h : Γ ⊢[PRAAx] below A N) :
    Γ ⊢[PRAAx] below (pw A k) N := by
  unfold below
  ipra_enter [hp,hn] using [pw]
  exact ModularArithmetic.prime_not_dvd_power _ _ _ hp ((h.allOpen.wk.wk.impE hp).impE hn)

theorem below_dvd (ha : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] dvd A B) (hb : Γ ⊢[PRAAx] below B N) :
    Γ ⊢[PRAAx] below A N := by
  unfold below
  ipra_enter [hp,hn] with [ha,h] using [subst_dvd]
  have hn' := (hb.allOpen.wk.wk.impE hp).impE hn
  exact .impI (hn'.wk.impE (dvd_trans' (prime_eq_succ_pred hp.wk)
    (Common.pos_of_one_le ha.wk) Prf.hyp0 h.wk))

theorem below_fact (h : Γ ⊢[PRAAx] lt m N) : Γ ⊢[PRAAx] below (fact m) N := by
  unfold below
  ipra_enter [hp,hn] with [h] using [fact,subst_ap2]
  exact Combinatorics.BellTouchard.not_dvd_fact hp _ (le_trans h hn)

theorem below_of_factorial (ha : Γ ⊢[PRAAx] le one A)
    (hm : Γ ⊢[PRAAx] lt m N) (h : Γ ⊢[PRAAx] dvd A (pw (fact m) k)) :
    Γ ⊢[PRAAx] below A N :=
  below_dvd ha h (below_pow k (below_fact hm))

theorem ratio_of_below (B : PTm n) (ha : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] below A N) : Γ ⊢[PRAAx] ratioBelow A B N := by
  unfold ratioBelow
  ipra_enter [hp,hn] with [ha]
  exact le_congr (val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le ha)
    ((h.allOpen.wk.wk.impE hp).impE hn)).eqSymm (.eqRefl _) (zero_le _)

theorem ratio_mul (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] ratioBelow A B N) (g : Γ ⊢[PRAAx] ratioBelow C D N) :
    Γ ⊢[PRAAx] ratioBelow (A*C) (B*D) N := by
  unfold ratioBelow
  ipra_enter [hp,hn] with [ha,hb,hc,hd]
  exact le_congr (val_mul hp (Common.pos_of_one_le ha) (Common.pos_of_one_le hc)).eqSymm
    (val_mul hp (Common.pos_of_one_le hb) (Common.pos_of_one_le hd)).eqSymm
    (add_le_add₂ ((h.allOpen.wk.wk.impE hp).impE hn) ((g.allOpen.wk.wk.impE hp).impE hn))

theorem ratio_of_dvd (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hm : Γ ⊢[PRAAx] lt m N) (h : Γ ⊢[PRAAx] dvd A (B*pw (fact m) k)) :
    Γ ⊢[PRAAx] ratioBelow A B N := by
  unfold ratioBelow
  ipra_enter [hp,hn] with [ha,hb,hm,h] using [subst_dvd,fact,pw,subst_ap2]
  ipra_scope p sh Δ shifting [m,k]
  have u := Common.pos_pw (Γ := Δ) (fact_pos m') k'
  have v := Common.pos_of_one_le hb
  have e := val_zero_of_not_dvd hp.andE₁ u
    (not_dvd_of_factorial_power p m' k' _ hp (le_trans hm hn) u (dvd_self' u))
  exact le_congr (.eqRefl _) ((val_mul hp v u).eqTrans
    ((congrAdd (.eqRefl _) e).eqTrans (add_zero _)))
    (val_mono hp.andE₁ (Common.pos_of_one_le ha) (Common.pos_mul v u) h)

theorem dvd_of_ratio (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] ratioBelow A B N) :
    Γ ⊢[PRAAx] dvd A (B*pw (fact (pred N)) A) := by
  refine dvd_of_all_val_le (Common.pos_of_one_le ha)
    (Common.pos_mul (Common.pos_of_one_le hb) (Common.pos_pw (fact_pos _) _)) ?_
  ipra_enter [hi] with [ha,hb,hn] using [fact,pw,subst_ap2]
  ipra_scope p sh Δ shifting [A,B,N]
  have hp := prime_of_isP hi
  have u := Common.pos_pw (Γ := Δ) (fact_pos (pred N')) A'
  have prod := val_mul hp (Common.pos_of_one_le hb) u
  have late := h.allOpen.wk.impE hp
  refine le_congr (.eqRefl _) prod.eqSymm ?_
  ipra_cases lt_or_le p N' as [small,large] with [hp,ha,hn,u,late]
  · have bound := Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le hn) small)
    have div := divides_factorial _ _ bound (le_trans Common.one_le_two hp.andE₁)
    have fit := le_val_of_dvd hp.andE₁ u (Smooth.pw_dvd_base A' (prime_eq_succ_pred hp) div)
    exact le_trans (val_le hp.andE₁ (Common.pos_of_one_le ha)) (le_trans fit (le_add_left _ _))
  · exact le_trans (late.impE large) (le_add_right _ _)

theorem dvd_of_below (ha : Γ ⊢[PRAAx] le one A) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] below A N) :
    Γ ⊢[PRAAx] dvd A (pw (fact (pred N)) A) :=
  dvd_congr (one_mul _) (dvd_of_ratio ha (le_refl one) hn (ratio_of_below _ ha h))

theorem below_at {p : PTm n} (h : Γ ⊢[PRAAx] below A N)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] neg (dvd p A) := by
  unfold below at h
  ipra_elim h at p with [hp,hn] using [subst_dvd,subst_prime]

theorem prime_not_dvd_product (f : PTm 2) (m x : PTm n) {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (dvd (Syn.shift p) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] neg (dvd p (ap2 (prodF f) m x)) := by
  ipra_induct_upto m using [subst_dvd,subst_ap2]
  · exact .impI ((ValuationMul.not_dvd_one hp.wk.andE₁).impE
      (dvd_congr (prod_zero f x) Prf.hyp0))
  ipra_step [ih,hi] with [hp] using [subst_prime,subst_dvd,subst_ap2]
  have nd := ModularArithmetic.prime_not_dvd_mul hp ih (h.allOpen.wk.wk.impE hi)
  exact .impI (nd.wk.impE (dvd_congr (prod_succ f _ _) Prf.hyp0))

def factorsBelow (f : PTm 2) (m x N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ below (inst2 f (var 0) (Syn.shift x)) (Syn.shift N))

ipra_subst factorsBelow [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_below]

theorem below_product (f : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] factorsBelow f m x N) :
    Γ ⊢[PRAAx] below (ap2 (prodF f) m x) N := by
  unfold below
  ipra_enter [hp,hn] with [h] using [subst_ap2,subst_factorsBelow]
  refine prime_not_dvd_product _ _ _ hp ?_
  ipra_enter [hi] with [hp,hn] using [subst_prime]
  have step := h.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_le,subst_prime,Syn.shift,Syn.subst_var] at step
  exact below_at (step.wk.impE hi) hp hn

#print axioms below_of_factorial
#print axioms ratio_of_below
#print axioms ratio_mul
#print axioms ratio_of_dvd
#print axioms dvd_of_ratio
#print axioms dvd_of_below
#print axioms below_product

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport
