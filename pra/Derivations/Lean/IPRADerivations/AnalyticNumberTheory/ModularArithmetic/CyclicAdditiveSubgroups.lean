import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerCharacterKernel

/-! # Cyclic additive subgroup orders modulo `R` and full-order criteria for `primePowerChar`

Extends `PrimePowerCharacterKernel.lean` with:

1. Exact additive order `addOrder R c := quo R (gcd R c)` of `c` in `ℤ/Rℤ`:
   - `subst_addOrder`, `addOrder_one_le`, `dvd_addOrder_modulus`, `addOrder_le`
   - `dvd_modulus_addOrder_mul`, `dvd_addOrder_of_dvd_mul`, `addOrder_congr_rem`
   - `addOrder_mul_rem_inj` (injectivity of `i ↦ rem (i * c) R` on `[0, addOrder R c)`)
   - `addOrder_of_coprime`, `unit_mul_rem_inj`
2. Prime-power specializations and full-order criteria for `primePowerChar p s u`:
   - `coprime_pow_of_prime_not_dvd`, `addOrder_primePower_of_not_dvd`
   - `primePowerChar_not_dvd_iff_char_one_ne_zero`
   - `odd_primePowerChar_not_dvd_of_fermat_ne_one` (non-Wieferich mod-`p^2` criterion)
   - `dyadic_primePowerChar_not_dvd_of_rem_eight` (mod-`8` `{3, 5}` criterion)
   - `primePowerChar_addOrder_eq_pow`

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left pos_of_eq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Additive order in `ℤ/Rℤ`
-- ============================================================================

/-- Additive order of `c` in `ℤ/Rℤ`, defined as `R / gcd(R, c)`. -/
def addOrder (R c : PTm n) : PTm n :=
  quo R (gcd R c)

@[simp] theorem subst_addOrder {m : ℕ} (σ : Fin n → PTm m) (R c : PTm n) :
    Syn.subst σ (addOrder R c) = addOrder (Syn.subst σ R) (Syn.subst σ c) := by
  simp only [addOrder, quo, subst_ap2, Gcd.subst_gcd]

private theorem quo_one_eq_self' (t : PTm n) : Γ ⊢[PRAAx] quo t one ≐ t :=
  have hr : Γ ⊢[PRAAx] rem t one ≐ zero :=
    le_antisymm
      (Common.le_of_lt_succ (div_mod_at (x := t) (Common.succ_pos zero)).andE₂)
      (zero_le _)
  (one_mul _).eqSymm.eqTrans
    ((add_zero _).eqSymm.eqTrans
      ((congrAdd (.eqRefl _) hr.eqSymm).eqTrans (div_mod_eq t one).eqSymm))

theorem addOrder_one_le {R c : PTm n} (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (addOrder R c) := by
  have hRpos : Γ ⊢[PRAAx] R ≐ succ (pred R) := Common.pos_of_one_le hR
  have eR : Γ ⊢[PRAAx] R ≐ gcd R c * addOrder R c :=
    factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) R c).andE₁
  have hpos : Γ ⊢[PRAAx] addOrder R c ≐ succ (pred (addOrder R c)) := pos_of_eq_mul hRpos eR
  exact le_congr (.eqRefl one) hpos.eqSymm (Common.one_le_succ _)

theorem dvd_addOrder_modulus (R c : PTm n) :
    Γ ⊢[PRAAx] dvd (addOrder R c) R :=
  dvd_of_multiple ((factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) R c).andE₁).eqTrans (mul_comm _ _))

theorem addOrder_le {R c : PTm n} (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (addOrder R c) R :=
  dvd_le_of_pos (dvd_addOrder_modulus R c) (Common.pos_of_one_le hR)

theorem dvd_modulus_addOrder_mul (R c : PTm n) :
    Γ ⊢[PRAAx] dvd R (addOrder R c * c) := by
  have hd := Gcd.gcd_dvd_all (Γ := Γ) R c
  have eR : Γ ⊢[PRAAx] R ≐ gcd R c * addOrder R c := factor_of_dvd hd.andE₁
  have ec : Γ ⊢[PRAAx] c ≐ gcd R c * quo c (gcd R c) := factor_of_dvd hd.andE₂
  refine dvd_of_multiple (k := quo c (gcd R c)) ?_
  exact (congrMul (.eqRefl (addOrder R c)) ec).eqTrans
    ((by ipra_ring : _ ⊢[PRAAx] addOrder R c * (gcd R c * quo c (gcd R c)) ≐
        (gcd R c * addOrder R c) * quo c (gcd R c)).eqTrans
      (congrMul eR.eqSymm (.eqRefl _)))

theorem dvd_addOrder_of_dvd_mul {R c m : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] dvd R (m * c)) :
    Γ ⊢[PRAAx] dvd (addOrder R c) m := by
  have hRpos : Γ ⊢[PRAAx] R ≐ succ (pred R) := Common.pos_of_one_le hR
  have hgpos : Γ ⊢[PRAAx] gcd R c ≐ succ (pred (gcd R c)) :=
    Foundations.ChineseRemainder.gcd_pos (B := c) hRpos
  have hdiv := Gcd.gcd_dvd_all (Γ := Γ) R c
  have eR : Γ ⊢[PRAAx] R ≐ gcd R c * addOrder R c := factor_of_dvd hdiv.andE₁
  have ec : Γ ⊢[PRAAx] c ≐ gcd R c * quo c (gcd R c) := factor_of_dvd hdiv.andE₂
  have em : Γ ⊢[PRAAx] m * c ≐ R * quo (m * c) R := factor_of_dvd hd
  have heq : Γ ⊢[PRAAx] gcd R c * (quo c (gcd R c) * m) ≐
      gcd R c * (addOrder R c * quo (m * c) R) := by
    have h1 : Γ ⊢[PRAAx] m * (gcd R c * quo c (gcd R c)) ≐ (gcd R c * addOrder R c) * quo (m * c) R :=
      (congrMul (.eqRefl m) ec.eqSymm).eqTrans (em.eqTrans (congrMul eR (.eqRefl _)))
    exact (by ipra_ring : _ ⊢[PRAAx] gcd R c * (quo c (gcd R c) * m) ≐
        m * (gcd R c * quo c (gcd R c))).eqTrans (h1.eqTrans (by ipra_ring))
  have hmul : Γ ⊢[PRAAx] quo c (gcd R c) * m ≐ addOrder R c * quo (m * c) R :=
    Common.mul_cancel_eq hgpos heq
  exact Gcd.gauss (Gcd.coprime_quotients hgpos) (dvd_of_multiple hmul)

theorem addOrder_congr_rem {R c c' : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (hrem : Γ ⊢[PRAAx] rem c R ≐ rem c' R) :
    Γ ⊢[PRAAx] addOrder R c ≐ addOrder R c' := by
  have hRpos := Common.pos_of_one_le hR
  have hg : Γ ⊢[PRAAx] gcd R c ≐ gcd R c' :=
    (Gcd.gcd_comm R c).eqTrans
      (((Euler.gcd_remainder_left hRpos c).eqSymm).eqTrans
        ((Gcd.congrGcd hrem (.eqRefl R)).eqTrans
          ((Euler.gcd_remainder_left hRpos c').eqTrans (Gcd.gcd_comm c' R))))
  exact congrAp2 quoF (.eqRefl R) hg

private theorem addOrder_mul_rem_eq_of_le {R c i j : PTm n}
    (hR : Γ ⊢[PRAAx] le one R)
    (_hi : Γ ⊢[PRAAx] lt i (addOrder R c)) (hj : Γ ⊢[PRAAx] lt j (addOrder R c))
    (hle : Γ ⊢[PRAAx] le i j)
    (heq : Γ ⊢[PRAAx] rem (i * c) R ≐ rem (j * c) R) :
    Γ ⊢[PRAAx] i ≐ j := by
  let d := monus j i
  have hsum : Γ ⊢[PRAAx] j ≐ i + d := eq_add_of_le hle
  have hmul : Γ ⊢[PRAAx] i * c + d * c ≐ j * c :=
    (add_mul i d c).eqSymm.eqTrans (congrMul hsum.eqSymm (.eqRefl c))
  have di := div_mod_eq (Γ := Γ) (i * c) R
  have dj := div_mod_eq (Γ := Γ) (j * c) R
  have hcancel : Γ ⊢[PRAAx] R * quo (i * c) R + d * c ≐ R * quo (j * c) R := by
    have h1 : Γ ⊢[PRAAx] (R * quo (i * c) R + d * c) + rem (i * c) R ≐
        (R * quo (j * c) R) + rem (i * c) R := by
      have s1 : Γ ⊢[PRAAx] (R * quo (i * c) R + d * c) + rem (i * c) R ≐
          (R * quo (i * c) R + rem (i * c) R) + d * c := by ipra_ring
      exact s1.eqTrans ((congrAdd di.eqSymm (.eqRefl (d * c))).eqTrans
        (hmul.eqTrans (dj.eqTrans (congrAdd (.eqRefl _) heq.eqSymm))))
    exact add_right_cancel h1
  have hdvd_R : Γ ⊢[PRAAx] dvd R (d * c) :=
    (Division.rem_add_mul (d * c) R (quo (i * c) R)).eqSymm.eqTrans
      ((rem_of_eq ((add_comm (d * c) (R * quo (i * c) R)).eqTrans hcancel)).eqTrans
        ((rem_of_eq (zero_add (R * quo (j * c) R)).eqSymm).eqTrans
          ((Division.rem_add_mul zero R (quo (j * c) R)).eqTrans (rem_zero R))))
  have hdvd_ord : Γ ⊢[PRAAx] dvd (addOrder R c) d := dvd_addOrder_of_dvd_mul hR hdvd_R
  have hd_lt : Γ ⊢[PRAAx] lt d (addOrder R c) :=
    lt_of_le_of_lt (le_of_eq_add (d := i) (hsum.eqTrans (add_comm i d))) hj
  have hd0 : Γ ⊢[PRAAx] d ≐ zero := by
    refine .orE (zero_or_succ d) Prf.hyp0 ?_
    have hge := dvd_le_of_pos hdvd_ord.wk Prf.hyp0
    exact .botE _ (lt_irrefl (addOrder R c) _ (lt_of_le_of_lt hge hd_lt.wk))
  exact (add_zero i).eqSymm.eqTrans ((congrAdd (.eqRefl i) hd0.eqSymm).eqTrans hsum.eqSymm)

/-- Injectivity of `i ↦ rem (i * c) R` on `[0, addOrder R c)`. -/
theorem addOrder_mul_rem_inj {R c i j : PTm n}
    (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt i (addOrder R c)) (hj : Γ ⊢[PRAAx] lt j (addOrder R c))
    (heq : Γ ⊢[PRAAx] rem (i * c) R ≐ rem (j * c) R) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (le_total i j) ?_ ?_
  · exact addOrder_mul_rem_eq_of_le hR.wk hi.wk hj.wk Prf.hyp0 heq.wk
  · exact (addOrder_mul_rem_eq_of_le hR.wk hj.wk hi.wk Prf.hyp0 heq.eqSymm.wk).eqSymm

/-- A unit `c` modulo `R` has full additive order `R`. -/
theorem addOrder_of_coprime {R c : PTm n} (hcop : Γ ⊢[PRAAx] gcd R c ≐ one) :
    Γ ⊢[PRAAx] addOrder R c ≐ R :=
  (congrAp2 quoF (.eqRefl R) hcop).eqTrans (quo_one_eq_self' R)

/-- Injectivity of `i ↦ rem (i * c) R` on `[0, R)` when `gcd(R, c) = 1`. -/
theorem unit_mul_rem_inj {R c i j : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (hcop : Γ ⊢[PRAAx] gcd R c ≐ one)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R)
    (heq : Γ ⊢[PRAAx] rem (i * c) R ≐ rem (j * c) R) :
    Γ ⊢[PRAAx] i ≐ j := by
  have ho := addOrder_of_coprime hcop
  exact addOrder_mul_rem_inj hR
    (lt_congr (.eqRefl i) ho.eqSymm hi)
    (lt_congr (.eqRefl j) ho.eqSymm hj) heq

-- ============================================================================
-- Section 2: Prime-power specializations and `primePowerChar` full-order criteria
-- ============================================================================

theorem coprime_pow_of_prime_not_dvd {p s c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hnd : Γ ⊢[PRAAx] neg (dvd p c)) :
    Γ ⊢[PRAAx] gcd (pw p s) c ≐ one :=
  coprime_pow_left (gcd_prime hp hnd) s

theorem addOrder_primePower_of_not_dvd {p s c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hnd : Γ ⊢[PRAAx] neg (dvd p c)) :
    Γ ⊢[PRAAx] addOrder (pw p s) c ≐ pw p s :=
  addOrder_of_coprime (coprime_pow_of_prime_not_dvd hp hnd)

/-- For prime `p`, `1 ≤ s`, and `gcd(p, u) = 1`, `primePowerChar p s u` is coprime to `p`
iff its level-`1` reduction `primePowerChar p 1 u` is nonzero. -/
theorem primePowerChar_not_dvd_iff_char_one_ne_zero {p s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    (Γ ⊢[PRAAx] neg (dvd p (primePowerChar p s u))) ↔
      (Γ ⊢[PRAAx] neg (primePowerChar p one u ≐ zero)) := by
  constructor
  · intro hnd
    refine .impI ?_
    have hd1 : ((primePowerChar p one u ≐ zero) :: Γ) ⊢[PRAAx]
        dvd (pw p one) (primePowerChar p s u) :=
      (primePowerChar_dvd_pow_iff (Γ := (primePowerChar p one u ≐ zero) :: Γ) (t := one)
        hp.wk hs.wk hu.wk).mpr Prf.hyp0
    exact hnd.wk.impE (dvd_congr_left (Common.pw_one p) hd1)
  · intro hne
    refine .impI ?_
    have hd1 : (dvd p (primePowerChar p s u) :: Γ) ⊢[PRAAx]
        dvd (pw p one) (primePowerChar p s u) :=
      dvd_congr_left (Common.pw_one p).eqSymm Prf.hyp0
    have hz : (dvd p (primePowerChar p s u) :: Γ) ⊢[PRAAx] primePowerChar p one u ≐ zero :=
      (primePowerChar_dvd_pow_iff (Γ := dvd p (primePowerChar p s u) :: Γ) (t := one)
        hp.wk hs.wk hu.wk).mp hd1
    exact hne.wk.impE hz

/-- Non-Wieferich criterion: for an odd prime `p`, `1 ≤ s`, and unit `u` with
`u^(p-1) ≢ 1 (mod p^2)`, `p ∤ primePowerChar p s u` (hence full additive order `p^s`). -/
theorem odd_primePowerChar_not_dvd_of_fermat_ne_one {p s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hne : Γ ⊢[PRAAx] neg (p ≐ two))
    (hs : Γ ⊢[PRAAx] le one s) (hu : Γ ⊢[PRAAx] gcd p u ≐ one)
    (hferm : Γ ⊢[PRAAx] neg (rem (pw u (pred p)) (p * p) ≐ one)) :
    Γ ⊢[PRAAx] neg (dvd p (primePowerChar p s u)) := by
  refine .impI ?_
  let Δ := dvd p (primePowerChar p s u) :: Γ
  have hchar1 : Δ ⊢[PRAAx] primePowerChar p one u ≐ zero :=
    (primePowerChar_dvd_pow_iff (Γ := Δ) (t := one) hp.wk hs.wk hu.wk).mp
      (dvd_congr_left (Common.pw_one p).eqSymm Prf.hyp0)
  let v := pw u (pred p)
  have hvp : Δ ⊢[PRAAx] rem v p ≐ one :=
    (RSA.fermat_unit_at hp.wk (neg_dvd_of_prime_coprime hp.wk hu.wk)).eqTrans
      (Euler.rem_small hp.andE₁.wk hp.andE₁.wk)
  have hvB : Δ ⊢[PRAAx] rem v (principalBaseModulus p) ≐ one :=
    (congrAp2 remF (.eqRefl v) (principalBaseModulus_of_ne_two hne.wk)).eqTrans hvp
  have hpow := primePowerChar_pow (Γ := Δ) (p := p) (s := one) (u := u) (pred p) hp.wk
    (coprime_primePowerModulus_of_coprime_prime (Γ := Δ) hu.wk)
  have hv0 : Δ ⊢[PRAAx] primePowerChar p one v ≐ zero :=
    hpow.eqTrans
      ((rem_of_eq ((congrMul (.eqRefl (pred p)) hchar1).eqTrans (mul_zero _))).eqTrans
        (rem_zero (pw p one)))
  have hremM := (primePowerChar_eq_zero_iff_principal (Γ := Δ) (s := one) hp.wk hvB).mp hv0
  have hM : Δ ⊢[PRAAx] primePowerModulus p one ≐ p * p :=
    (primePowerModulus_of_ne_two (s := one) hne.wk).eqTrans (congrMul (.eqRefl p) (Common.pw_one p))
  have hp2 : Δ ⊢[PRAAx] le two p := hp.andE₁.wk
  have hpp2 : Δ ⊢[PRAAx] le two (p * p) :=
    le_trans hp2 (le_congr (Common.mul_one_right p) (.eqRefl (p * p))
      (mul_le_mul_left p (le_trans Common.one_le_two hp2)))
  have h1rem : Δ ⊢[PRAAx] rem one (p * p) ≐ one := Euler.rem_small hpp2 hpp2
  have hrem_pp : Δ ⊢[PRAAx] rem v (p * p) ≐ one :=
    (congrAp2 remF (.eqRefl v) hM.eqSymm).eqTrans
      (hremM.eqTrans ((congrAp2 remF (.eqRefl one) hM).eqTrans h1rem))
  exact hferm.wk.impE hrem_pp

/-- Dyadic full-order criterion: for `1 ≤ s` and `u ≡ 3` or `u ≡ 5 (mod 8)`,
`2 ∤ primePowerChar 2 s u` (hence full additive order `2^s`). -/
theorem dyadic_primePowerChar_not_dvd_of_rem_eight {s u : PTm n}
    (hs : Γ ⊢[PRAAx] le one s)
    (h8 : Γ ⊢[PRAAx] (rem u (num 8) ≐ num 3) ⋎ (rem u (num 8) ≐ num 5)) :
    Γ ⊢[PRAAx] neg (dvd two (primePowerChar two s u)) := by
  have hp2 : Γ ⊢[PRAAx] prime two := PhiLower.prime_two
  have hM8 : Γ ⊢[PRAAx] primePowerModulus two one ≐ num 8 :=
    (primePowerModulus_of_eq_two (p := two) (s := one) (.eqRefl two)).eqTrans
      ((congrMul (.eqRefl (two * two)) (Common.pw_one two)).eqTrans (by ipra_ring))
  have h2dvd8 : Γ ⊢[PRAAx] dvd two (num 8) := dvd_of_multiple (k := num 4) (by ipra_ring)
  have h8pos : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ succ (pred (num 8)) := Euler.N_pos (by ipra_le!)
  have hg5 : Γ ⊢[PRAAx] primePowerGenerator two ≐ num 5 :=
    primePowerGenerator_of_eq_two (p := two) (.eqRefl two)
  have h5s : Γ ⊢[PRAAx] rem (num 5) (num 8) ≐ num 5 :=
    (Division.div_mod_of_lt h8pos (by ipra_le!)).andE₂
  have h1p2 : Γ ⊢[PRAAx] rem one (pw two one) ≐ one :=
    (congrAp2 remF (.eqRefl one) (Common.pw_one two)).eqTrans
      (Euler.rem_small (le_refl two) (le_refl two))
  have hu2_of : ∀ {Δ : List (Fm PTm n)} {r : PTm n},
      (Δ ⊢[PRAAx] dvd two (num 8)) → (Δ ⊢[PRAAx] prime two) →
      (Δ ⊢[PRAAx] rem u (num 8) ≐ r) → (Δ ⊢[PRAAx] rem r two ≐ one) →
      (Δ ⊢[PRAAx] gcd two u ≐ one) := fun {Δ r} h2d hp2' hur hr2 => by
    have hu_rem2 : Δ ⊢[PRAAx] rem u two ≐ one :=
      (rem_rem_of_dvd h2d).eqSymm.eqTrans ((rem_of_eq hur).eqTrans hr2)
    have hnd2 : Δ ⊢[PRAAx] neg (dvd two u) :=
      .impI (succ_ne_zero (a := zero) (hu_rem2.wk.eqSymm.eqTrans Prf.hyp0))
    exact gcd_prime hp2' hnd2
  have hchar_five : ∀ {Δ : List (Fm PTm n)} {v : PTm n},
      (Δ ⊢[PRAAx] prime two) → (Δ ⊢[PRAAx] primePowerModulus two one ≐ num 8) →
      (Δ ⊢[PRAAx] primePowerGenerator two ≐ num 5) → (Δ ⊢[PRAAx] rem (num 5) (num 8) ≐ num 5) →
      (Δ ⊢[PRAAx] rem one (pw two one) ≐ one) →
      (Δ ⊢[PRAAx] rem v (num 8) ≐ num 5) →
      (Δ ⊢[PRAAx] primePowerChar two one v ≐ one) := fun {Δ v} hp2' hM8' hg5' h5s' h1p2' hv => by
    have hrem : Δ ⊢[PRAAx] rem v (primePowerModulus two one) ≐
        rem (primePowerGenerator two) (primePowerModulus two one) :=
      (congrAp2 remF (.eqRefl v) hM8').eqTrans
        (hv.eqTrans (h5s'.eqSymm.eqTrans
          (congrAp2 remF hg5'.eqSymm hM8'.eqSymm)))
    exact (primePowerChar_congr_rem hrem).eqTrans
      ((primePowerChar_generator (s := one) hp2').andE₂.eqTrans h1p2')
  refine .orE h8 ?_ ?_
  · let Δ := (rem u (num 8) ≐ num 3) :: Γ
    have h3r : Δ ⊢[PRAAx] rem (num 3) two ≐ one :=
      (rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] (num 3 : PTm n) ≐ one + two * one)).eqTrans
        ((Division.rem_add_mul one two one).eqTrans (Euler.rem_small (by ipra_le!) (by ipra_le!)))
    have hu2 : Δ ⊢[PRAAx] gcd two u ≐ one := hu2_of h2dvd8.wk hp2.wk Prf.hyp0 h3r
    refine .impI ?_
    let Δ' := dvd two (primePowerChar two s u) :: Δ
    have hchar1 : Δ' ⊢[PRAAx] primePowerChar two one u ≐ zero :=
      (primePowerChar_dvd_pow_iff (Γ := Δ') (t := one) hp2.wk.wk hs.wk.wk hu2.wk).mp
        (dvd_congr_left (Common.pw_one two).eqSymm Prf.hyp0)
    let neg1 : PTm n := monus (primePowerModulus two one) one
    have hneg1_7 : Δ' ⊢[PRAAx] neg1 ≐ num 7 := by
      have hsub : Δ' ⊢[PRAAx] monus (num 8) one ≐ num 7 :=
        add_right_cancel (c := one)
          ((add_comm _ _).eqTrans ((eq_add_of_le (by ipra_le! : Δ' ⊢[PRAAx] le one (num 8))).eqSymm.eqTrans
            (by ipra_ring : Δ' ⊢[PRAAx] num 8 ≐ num 7 + one)))
      exact (congrMonus hM8.wk.wk (.eqRefl one)).eqTrans hsub
    have h3s : Δ' ⊢[PRAAx] rem (num 3) (num 8) ≐ num 3 :=
      (Division.div_mod_of_lt h8pos.wk.wk (by ipra_le!)).andE₂
    have hprod5 : Δ' ⊢[PRAAx] rem (u * neg1) (num 8) ≐ num 5 :=
      (Foundations.ChineseRemainder.rem_mul_congr_both h8pos.wk.wk
        (Prf.hyp1.eqTrans h3s.eqSymm)
        (rem_of_eq hneg1_7)).eqTrans
        ((rem_of_eq (by ipra_ring : Δ' ⊢[PRAAx] num 3 * num 7 ≐ num 5 + num 8 * two)).eqTrans
          ((Division.rem_add_mul (num 5) (num 8) two).eqTrans h5s.wk.wk))
    have h1 : Δ' ⊢[PRAAx] primePowerChar two one (u * neg1) ≐ one :=
      hchar_five hp2.wk.wk hM8.wk.wk hg5.wk.wk h5s.wk.wk h1p2.wk.wk hprod5
    have hneg_cop : Δ' ⊢[PRAAx] gcd two neg1 ≐ one :=
      coprime_prime_of_coprime_primePowerModulus (Γ := Δ') (s := one)
        (Gcd.coprime_symm (minus_one_unit (primePowerModulus two one)
          (Common.pos_of_one_le (primePowerModulus_one_le (Γ := Δ') hp2.wk.wk))))
    have h0 : Δ' ⊢[PRAAx] primePowerChar two one (u * neg1) ≐ zero :=
      (primePowerChar_mul_of_coprime_prime (Γ := Δ') hp2.wk.wk hu2.wk hneg_cop).eqTrans
        ((rem_of_eq ((congrAdd hchar1 (primePowerChar_neg_one (Γ := Δ') (p := two) (s := one) hp2.wk.wk)).eqTrans
          (add_zero zero))).eqTrans (rem_zero (pw two one)))
    exact succ_ne_zero (h1.eqSymm.eqTrans h0)
  · let Δ := (rem u (num 8) ≐ num 5) :: Γ
    have h5r : Δ ⊢[PRAAx] rem (num 5) two ≐ one :=
      (rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] (num 5 : PTm n) ≐ one + two * two)).eqTrans
        ((Division.rem_add_mul one two two).eqTrans (Euler.rem_small (by ipra_le!) (by ipra_le!)))
    have hu2 : Δ ⊢[PRAAx] gcd two u ≐ one := hu2_of h2dvd8.wk hp2.wk Prf.hyp0 h5r
    refine .impI ?_
    let Δ' := dvd two (primePowerChar two s u) :: Δ
    have hchar1 : Δ' ⊢[PRAAx] primePowerChar two one u ≐ zero :=
      (primePowerChar_dvd_pow_iff (Γ := Δ') (t := one) hp2.wk.wk hs.wk.wk hu2.wk).mp
        (dvd_congr_left (Common.pw_one two).eqSymm Prf.hyp0)
    have h1 : Δ' ⊢[PRAAx] primePowerChar two one u ≐ one :=
      hchar_five hp2.wk.wk hM8.wk.wk hg5.wk.wk h5s.wk.wk h1p2.wk.wk Prf.hyp1
    exact succ_ne_zero (h1.eqSymm.eqTrans hchar1)

/-- Any `u` whose `primePowerChar p s` value is not divisible by `p` has full additive
order `p^s` modulo `p^s`. -/
theorem primePowerChar_addOrder_eq_pow {p s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hnd : Γ ⊢[PRAAx] neg (dvd p (primePowerChar p s u))) :
    Γ ⊢[PRAAx] addOrder (pw p s) (primePowerChar p s u) ≐ pw p s :=
  addOrder_primePower_of_not_dvd hp hnd

#print axioms subst_addOrder
#print axioms addOrder_one_le
#print axioms dvd_addOrder_modulus
#print axioms addOrder_le
#print axioms dvd_modulus_addOrder_mul
#print axioms dvd_addOrder_of_dvd_mul
#print axioms addOrder_congr_rem
#print axioms addOrder_mul_rem_inj
#print axioms addOrder_of_coprime
#print axioms unit_mul_rem_inj
#print axioms coprime_pow_of_prime_not_dvd
#print axioms addOrder_primePower_of_not_dvd
#print axioms primePowerChar_not_dvd_iff_char_one_ne_zero
#print axioms odd_primePowerChar_not_dvd_of_fermat_ne_one
#print axioms dyadic_primePowerChar_not_dvd_of_rem_eight
#print axioms primePowerChar_addOrder_eq_pow

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
