import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidue
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor
import IPRADerivations.Combinatorics.LegendreFact
import IPRADerivations.Core.LogicTactics

/-! # Recovering Rational Prime Valuations from Modular Scalar Residues

For any prime `p`, precision `k`, exponent `s ≤ k`, and `p`-integral rational code `t`,
`p^s` divides `scalarResidue p k t` if and only if `p^s` divides `zabs (numeratorOf t)`.
Consequently, when `t = natCode (p^k) * y` is `p`-integral:
- `p^s ∣ scalarResidue p k (natCode (p^k) * y)` with `s ≤ k` implies `atLeast p ⟨s, k⟩ y`;
- `p^r ∣ scalarResidue p k (natCode (p^k) * y)` and `p^(r + 1) ∤ scalarResidue p k (natCode (p^k) * y)`
  with `r < k` imply `nonzero y` and exact signed valuation `value p y = ⟨r, k⟩`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open ValuationMul (val_unique val_congr not_val_lt)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeValuation (nonzero value val_prime_power subst_nonzero subst_value)
open RationalPrimeSumFloor (atLeast)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd' dvd_of_eq' gcd_comm_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monus_eq_zero {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] monus x y ≐ zero := h

private theorem dvd_trans_pos {m d x : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (h1 : Γ ⊢[PRAAx] dvd m d) (h2 : Γ ⊢[PRAAx] dvd d x) :
    Γ ⊢[PRAAx] dvd m x := by
  have e1 := eq_of_dvd' hm h1
  have e2 := eq_of_dvd' hd h2
  have eq : Γ ⊢[PRAAx] x ≐ m * (quo d m * quo x d) :=
    e2.eqTrans ((congrMul e1 (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  exact dvd_of_eq' hm eq

private theorem dvd_add_both {m a b : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (ha : Γ ⊢[PRAAx] dvd m a) (hb : Γ ⊢[PRAAx] dvd m b) :
    Γ ⊢[PRAAx] dvd m (a + b) := by
  have ea := eq_of_dvd' hm ha
  have eb := eq_of_dvd' hm hb
  have eq : Γ ⊢[PRAAx] a + b ≐ m * (quo a m + quo b m) :=
    (congrAdd ea eb).eqTrans (mul_add m _ _).eqSymm
  exact dvd_of_eq' hm eq

private theorem dvd_right_of_dvd_add {m a b : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hab : Γ ⊢[PRAAx] dvd m (a + b)) (ha : Γ ⊢[PRAAx] dvd m a) :
    Γ ⊢[PRAAx] dvd m b := by
  have eab := eq_of_dvd' hm hab
  have ea := eq_of_dvd' hm ha
  have hle_mul : Γ ⊢[PRAAx] le (m * quo a m) (m * quo (a + b) m) :=
    le_congr ea eab (le_add_right a b)
  have hle_q : Γ ⊢[PRAAx] le (quo a m) (quo (a + b) m) := by
    ipra_cases (lt_or_le (quo (a + b) m) (quo a m)) as [hlt, hge] with [hm, hle_mul]
    · have hbad := Order.mul_lt_mul_left (Common.one_le_of_pos hm) hlt
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hbad hle_mul))
    · exact hge
  have eb : Γ ⊢[PRAAx] b ≐ m * monus (quo (a + b) m) (quo a m) := by
    have e1 := natEq eab
    have e2 := natEq ea
    have e3 := natEq (eq_add_of_le hle_q)
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e1 e2 e3 ⊢
    linear_combination e1 - e2 + Groth.ι (Q.mk Γ m) * e3
  exact dvd_of_eq' hm eb

private theorem dvd_left_of_dvd_add {m a b : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hab : Γ ⊢[PRAAx] dvd m (a + b)) (hb : Γ ⊢[PRAAx] dvd m b) :
    Γ ⊢[PRAAx] dvd m a :=
  dvd_right_of_dvd_add hm (dvd_congr (add_comm a b) hab) hb

private theorem dvd_zabs_iff_of_dvd_sub {m c : PTm n} {a : ZT n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hd : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat c - a))) :
    Γ ⊢[PRAAx] Fm.iff (dvd m c) (dvd m (zabs a)) := by
  ipra_cases (le_total a.neg a.pos) as [hpos, hneg] with [hm, hd]
  · have hza : (le a.neg a.pos :: Γ) ⊢[PRAAx] zabs a ≐ monus a.pos a.neg :=
      (congrAdd (.eqRefl _) (monus_eq_zero hpos)).eqTrans (add_zero _)
    have hdiff_eq : (le a.neg a.pos :: Γ) ⊢[PRAAx]
        zabs (ZT.ofNat c - a) ≐ zabs (ZT.ofNat c - ZT.ofNat (zabs a)) := by
      apply zabs_congr (Γ := le a.neg a.pos :: Γ)
      have e1 := natEq (eq_add_of_le hpos)
      have e2 := natEq hza
      change Groth.ι (Q.mk _ (c + a.neg)) - Groth.ι (Q.mk _ (zero + a.pos)) =
        Groth.ι (Q.mk _ (c + zero)) - Groth.ι (Q.mk _ (zero + zabs a))
      simp only [Q.mk_add, Q.mk_zero, map_add, map_zero] at e1 e2 ⊢
      linear_combination -e1 + e2
    have hd' := dvd_congr hdiff_eq hd
    ipra_cases (le_total (zabs a) c) as [hle, hge] with [hm, hd']
    · let Δ1 : List (Fm PTm n) := le (zabs a) c :: le a.neg a.pos :: Γ
      have hz2 : Δ1 ⊢[PRAAx] zabs (ZT.ofNat c - ZT.ofNat (zabs a)) ≐ monus c (zabs a) := by
        change Δ1 ⊢[PRAAx] monus (c + zero) (zero + zabs a) + monus (zero + zabs a) (c + zero) ≐ monus c (zabs a)
        have h1 : Δ1 ⊢[PRAAx] c + zero ≐ c := add_zero c
        have h2 : Δ1 ⊢[PRAAx] zero + zabs a ≐ zabs a := zero_add (zabs a)
        have hm1 : Δ1 ⊢[PRAAx] monus (c + zero) (zero + zabs a) ≐ monus c (zabs a) := by
          ipra_rw [h1, h2]
        have hm2 : Δ1 ⊢[PRAAx] monus (zero + zabs a) (c + zero) ≐ zero := by
          ipra_rw [h1, h2]
          exact monus_eq_zero hle
        exact (congrAdd hm1 hm2).eqTrans (add_zero _)
      have hdm := dvd_congr hz2 hd'
      have hce : Δ1 ⊢[PRAAx] c ≐ zabs a + monus c (zabs a) := eq_add_of_le hle
      refine .andI (.impI ?_) (.impI ?_)
      · exact dvd_left_of_dvd_add hm.wk (dvd_congr hce.wk Prf.hyp0) hdm.wk
      · exact dvd_congr hce.wk.eqSymm (dvd_add_both hm.wk Prf.hyp0 hdm.wk)
    · let Δ2 : List (Fm PTm n) := le c (zabs a) :: le a.neg a.pos :: Γ
      have hz2 : Δ2 ⊢[PRAAx] zabs (ZT.ofNat c - ZT.ofNat (zabs a)) ≐ monus (zabs a) c := by
        change Δ2 ⊢[PRAAx] monus (c + zero) (zero + zabs a) + monus (zero + zabs a) (c + zero) ≐ monus (zabs a) c
        have h1 : Δ2 ⊢[PRAAx] c + zero ≐ c := add_zero c
        have h2 : Δ2 ⊢[PRAAx] zero + zabs a ≐ zabs a := zero_add (zabs a)
        have hm1 : Δ2 ⊢[PRAAx] monus (c + zero) (zero + zabs a) ≐ zero := by
          ipra_rw [h1, h2]
          exact monus_eq_zero hge
        have hm2 : Δ2 ⊢[PRAAx] monus (zero + zabs a) (c + zero) ≐ monus (zabs a) c := by
          ipra_rw [h1, h2]
        exact (congrAdd hm1 hm2).eqTrans (zero_add _)
      have hdm := dvd_congr hz2 hd'
      have hze : Δ2 ⊢[PRAAx] zabs a ≐ c + monus (zabs a) c := eq_add_of_le hge
      refine .andI (.impI ?_) (.impI ?_)
      · exact dvd_congr hze.wk.eqSymm (dvd_add_both hm.wk Prf.hyp0 hdm.wk)
      · exact dvd_left_of_dvd_add hm.wk (dvd_congr hze.wk Prf.hyp0) hdm.wk
  · have hza : (le a.pos a.neg :: Γ) ⊢[PRAAx] zabs a ≐ monus a.neg a.pos :=
      (congrAdd (monus_eq_zero hneg) (.eqRefl _)).eqTrans (zero_add _)
    have hsum_eq : (le a.pos a.neg :: Γ) ⊢[PRAAx] zabs (ZT.ofNat c - a) ≐ c + zabs a := by
      refine (zabs_congr (Γ := le a.pos a.neg :: Γ) (v := ZT.ofNat (c + zabs a)) ?_).eqTrans (zabs_ofNat _)
      have e1 := natEq (eq_add_of_le hneg)
      have e2 := natEq hza
      change Groth.ι (Q.mk _ (c + a.neg)) - Groth.ι (Q.mk _ (zero + a.pos)) =
        Groth.ι (Q.mk _ (c + zabs a)) - Groth.ι (Q.mk _ zero)
      simp only [Q.mk_add, Q.mk_zero, map_add, map_zero] at e1 e2 ⊢
      linear_combination e1 - e2
    have hsum := dvd_congr hsum_eq hd
    exact .andI (.impI (dvd_right_of_dvd_add hm.wk hsum.wk Prf.hyp0))
      (.impI (dvd_left_of_dvd_add hm.wk hsum.wk Prf.hyp0))

/-- For any prime `p`, exponent `s ≤ k`, and `p`-integral rational `t`, `p^s` divides
`scalarResidue p k t` if and only if `p^s` divides `zabs (numeratorOf t)`. -/
theorem scalar_residue_dvd_iff (p k s t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hsk : Γ ⊢[PRAAx] le s k) (ht : Γ ⊢[PRAAx] integral p t) :
    Γ ⊢[PRAAx] Fm.iff (dvd (pw p s) (scalarResidue p k t)) (dvd (pw p s) (zabs (numeratorOf t))) := by
  have hp_pos := Common.pos_of_two_le hp.andE₁
  ipra_cases (zero_or_succ k) as [hk0, hks] with [hp, hsk, ht, hp_pos]
  · have hs0 : _ ⊢[PRAAx] s ≐ zero :=
      le_antisymm (le_congr (.eqRefl s) hk0 hsk) (zero_le s)
    have hps1 : _ ⊢[PRAAx] pw p s ≐ one :=
      (congrAp2 powF hs0 (.eqRefl p)).eqTrans (pw_zero p)
    have hd1 : ∀ x : PTm n, _ ⊢[PRAAx] dvd (pw p s) x := fun x =>
      (congrAp2 remF (.eqRefl x) hps1).eqTrans (Euler.rem_one x)
    exact .andI (.impI (hd1 _).wk) (.impI (hd1 _).wk)
  · let Δk : List (Fm PTm n) := (k ≐ succ (pred k)) :: Γ
    let q := pw p k
    let m := pw p s
    let D := denominatorOf t
    let u := PowerResidue.inv D q
    let c := residue q t
    let r₀ := scalarResidue p k t
    have hq_pos : Δk ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw hp_pos k
    have hm_pos : Δk ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_pw hp_pos s
    have hq2 : Δk ⊢[PRAAx] le two q :=
      le_trans hp.andE₁ (le_base_pw (Common.one_le_of_pos hks))
    have hm_dvd_q : Δk ⊢[PRAAx] dvd m q := pw_dvd_pw hp_pos hsk
    have hD_pos : Δk ⊢[PRAAx] D ≐ succ (pred D) :=
      Common.pos_of_one_le (RationalNormalForm.denominator_positive (Γ := Δk) t)
    have hcop := Totient.coprime_pow hD_pos (gcd_comm_one hD_pos (gcd_prime hp ht)) k
    have hinv_rem : Δk ⊢[PRAAx] rem (D * u) q ≐ one :=
      (PowerResidue.inv_spec hq2 hcop).eqTrans
        (Division.div_mod_of_lt hq_pos (lt_of_lt_of_le (le_refl two) hq2)).andE₂
    have hDu_div : Δk ⊢[PRAAx] D * u ≐ q * quo (D * u) q + one :=
      (div_mod_at (x := D * u) hq_pos).andE₁.eqTrans (congrAdd (.eqRefl _) hinv_rem)
    have hcu_div : Δk ⊢[PRAAx] c * u ≐ q * quo (c * u) q + r₀ :=
      (div_mod_at (x := c * u) hq_pos).andE₁
    have hrel : Δk ⊢[PRAAx] c + q * (c * quo (D * u) q) ≐ D * r₀ + q * (quo (c * u) q * D) := by
      have e1 := natEq hDu_div
      have e2 := natEq hcu_div
      apply deriveNat
      simp only [Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one] at e1 e2 ⊢
      linear_combination -Groth.ι (Q.mk Δk c) * e1 + Groth.ι (Q.mk Δk D) * e2
    have hq_m : ∀ w : PTm n, Δk ⊢[PRAAx] dvd m (q * w) := fun w =>
      dvd_trans_pos hm_pos hq_pos hm_dvd_q (dvd_mul' hq_pos w (dvd_self' hq_pos))
    have hr_iff_c : Δk ⊢[PRAAx] Fm.iff (dvd m r₀) (dvd m c) := by
      refine .andI (.impI ?_) (.impI ?_)
      · have hdr : _ ⊢[PRAAx] dvd m (D * r₀) :=
          dvd_congr (mul_comm r₀ D) (dvd_mul' hm_pos.wk D Prf.hyp0)
        have hrhs := dvd_add_both hm_pos.wk hdr (hq_m (quo (c * u) q * D)).wk
        exact dvd_left_of_dvd_add hm_pos.wk (dvd_congr hrel.wk.eqSymm hrhs) (hq_m (c * quo (D * u) q)).wk
      · have hcu : _ ⊢[PRAAx] dvd m (c * u) := dvd_mul' hm_pos.wk u Prf.hyp0
        exact dvd_right_of_dvd_add hm_pos.wk (dvd_congr hcu_div.wk hcu) (hq_m (quo (c * u) q)).wk
    have hpair := pair_difference_multiple q (fstT t) (Common.one_le_of_pos hq_pos)
    have hm_pair : Δk ⊢[PRAAx] dvd m (zabs (ZT.ofNat c - numeratorOf t)) :=
      dvd_trans_pos hm_pos hq_pos hm_dvd_q hpair
    have hc_iff_num := dvd_zabs_iff_of_dvd_sub hm_pos hm_pair
    exact .andI (.impI (hc_iff_num.andE₁.wk.impE (hr_iff_c.andE₁.wk.impE Prf.hyp0)))
      (.impI (hr_iff_c.andE₂.wk.impE (hc_iff_num.andE₂.wk.impE Prf.hyp0)))

/-- Exact nonnegative valuation of a `p`-integral rational `t` from exact `p^r`-divisibility
of `scalarResidue p k t` with `r < k`. -/
theorem integral_value_of_scalar_residue (p k r t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] lt r k) (ht : Γ ⊢[PRAAx] integral p t)
    (hdvd : Γ ⊢[PRAAx] dvd (pw p r) (scalarResidue p k t))
    (hndvd : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) (scalarResidue p k t))) :
    Γ ⊢[PRAAx] nonzero t ⋏ ZT.eq (value p t) (ZT.ofNat r) := by
  let X := zabs (numeratorOf t)
  have hp_pos := Common.pos_of_two_le hp.andE₁
  have hpr_pos := Common.pos_pw hp_pos r
  have hdr : Γ ⊢[PRAAx] dvd (pw p r) X :=
    (scalar_residue_dvd_iff p k r t hp (le_of_lt hrk) ht).andE₁.impE hdvd
  have hndr : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) X) :=
    .impI (hndvd.wk.impE ((scalar_residue_dvd_iff p k (succ r) t hp hrk ht).andE₂.wk.impE Prf.hyp0))
  have hX_pos : Γ ⊢[PRAAx] X ≐ succ (pred X) := by
    ipra_cases (zero_or_succ X) as [h0, hs] with [hndr]
    · exact .botE _ (hndr.impE (dvd_congr h0.eqSymm (rem_zero _)))
    · exact hs
  have hX_fac := eq_of_dvd' hpr_pos hdr
  have hnd_quo : Γ ⊢[PRAAx] neg (dvd p (quo X (pw p r))) := by
    refine .impI ?_
    let Δq : List (Fm PTm n) := dvd p (quo X (pw p r)) :: Γ
    have hq_fac : Δq ⊢[PRAAx] quo X (pw p r) ≐ p * quo (quo X (pw p r)) p :=
      eq_of_dvd' hp_pos.wk Prf.hyp0
    have heq : Δq ⊢[PRAAx] X ≐ pw p (succ r) * quo (quo X (pw p r)) p :=
      hX_fac.wk.eqTrans ((congrMul (.eqRefl _) hq_fac).eqTrans
        ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul (pw_succ p r).eqSymm (.eqRefl _))))
    exact hndr.wk.impE (dvd_of_eq' (Common.pos_pw hp_pos.wk (succ r)) heq)
  have hvnum : Γ ⊢[PRAAx] val p X ≐ r := val_unique hp.andE₁ hX_pos hX_fac hnd_quo
  have hvden : Γ ⊢[PRAAx] val p (denominatorOf t) ≐ zero := denominator_valuation_zero p t hp ht
  have heq : Γ ⊢[PRAAx] ZT.eq (value p t) (ZT.ofNat r) :=
    (congrAdd hvnum (.eqRefl zero)).eqTrans (congrAdd (.eqRefl r) hvden.eqSymm)
  exact .andI (Common.one_le_of_pos hX_pos) heq

/-- Exact signed valuation `⟨r, k⟩` (`r - k`) of any rational `y` whose cleared multiple
`natCode (p^k) * y` is `p`-integral and has `scalarResidue p k` divisible by `p^r` but not `p^(r + 1)`. -/
theorem cleared_value_of_scalar_residue (p k r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hrk : Γ ⊢[PRAAx] lt r k)
    (hint : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) y))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p r) (scalarResidue p k (multiply (natCode (pw p k)) y)))
    (hndvd : Γ ⊢[PRAAx] neg (dvd (pw p (succ r)) (scalarResidue p k (multiply (natCode (pw p k)) y)))) :
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y) (⟨r, k⟩ : ZT n) := by
  let t := multiply (natCode (pw p k)) y
  have ht := integral_value_of_scalar_residue p k r t hp hrk hint hdvd hndvd
  have hny : Γ ⊢[PRAAx] nonzero y := (RationalPrimeFactors.factors _ _ ht.andE₁).andE₂
  have hq1 := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have hmul := natural_multiple_value p (pw p k) y hp hq1 hny
  have hvk := val_prime_power p k hp
  refine .andI hny (ZT.derive ?_)
  have e1 := ZT.toZ_eq ht.andE₂
  have e2 := ZT.toZ_eq hmul.andE₂
  have ek := natEq hvk
  have hrk_z : ZT.toZ Γ (⟨r, k⟩ : ZT n) = ZT.toZ Γ (ZT.ofNat r) - ZT.toZ Γ (ZT.ofNat k) := by
    simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero]
    ring
  rw [ZT.toZ_add, ZT.toZ_ofNat, ek, ← ZT.toZ_ofNat] at e2
  rw [hrk_z]
  linear_combination e1 - e2

/-- Lower valuation bound `atLeast p ⟨s, k⟩ y` (`nonzero y → s - k ≤ value p y`) whenever
`natCode (p^k) * y` is `p`-integral and `p^s` divides its `scalarResidue` (`s ≤ k`). -/
theorem cleared_atLeast_of_scalar_residue (p k s y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hsk : Γ ⊢[PRAAx] le s k)
    (hint : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) y))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p s) (scalarResidue p k (multiply (natCode (pw p k)) y))) :
    Γ ⊢[PRAAx] atLeast p (⟨s, k⟩ : ZT n) y := by
  unfold atLeast
  ipra_enter [hny] with [hp, hsk, hint, hdvd] using [subst_nonzero, subst_value]
  let Δy : List (Fm PTm n) := nonzero y :: Γ
  let t := multiply (natCode (pw p k)) y
  have hp_pos : Δy ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.andE₁
  have hq1 : Δy ⊢[PRAAx] le one (pw p k) := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have hmul := natural_multiple_value p (pw p k) y hp hq1 hny
  have hvk : Δy ⊢[PRAAx] val p (pw p k) ≐ k := val_prime_power p k hp
  have hX_pos := Common.pos_of_one_le hmul.andE₁
  have hds : Δy ⊢[PRAAx] dvd (pw p s) (zabs (numeratorOf t)) :=
    (scalar_residue_dvd_iff p k s t hp hsk hint).andE₁.impE hdvd
  have hX_fac := eq_of_dvd' (Common.pos_pw hp_pos s) hds
  have hsv : Δy ⊢[PRAAx] le s (val p (zabs (numeratorOf t))) :=
    .orE (lt_or_le (val p (zabs (numeratorOf t))) s)
      (not_val_lt hp.andE₁.wk hX_pos.wk hX_fac.wk Prf.hyp0) Prf.hyp0
  have hvden : Δy ⊢[PRAAx] val p (denominatorOf t) ≐ zero := denominator_valuation_zero p t hp hint
  have hmul_nat : Δy ⊢[PRAAx]
      val p (zabs (numeratorOf t)) + (zero + (value p y).neg) ≐
      val p (pw p k) + (value p y).pos + val p (denominatorOf t) := hmul.andE₂
  have heq_lhs : Δy ⊢[PRAAx] s + (value p y).neg ≐ s + (zero + (value p y).neg) :=
    congrAdd (.eqRefl s) (zero_add _).eqSymm
  have heq_rhs : Δy ⊢[PRAAx]
      val p (zabs (numeratorOf t)) + (zero + (value p y).neg) ≐ (value p y).pos + k := by
    refine hmul_nat.eqTrans ?_
    refine (congrAdd (congrAdd hvk (.eqRefl _)) hvden).eqTrans ?_
    exact (add_zero _).eqTrans (add_comm k _)
  exact le_congr heq_lhs.eqSymm heq_rhs (add_le_add_right _ hsv)

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
