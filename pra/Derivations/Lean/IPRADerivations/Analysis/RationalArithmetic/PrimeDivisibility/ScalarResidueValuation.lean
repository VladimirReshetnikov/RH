import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidue
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor
import IPRADerivations.Combinatorics.LegendreFact
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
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
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_add' dvd_sub' dvd_trans' dvd_mul' eq_of_dvd' dvd_of_eq' gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_iff_of_dvd_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
      ipra_lc 𝔞 D * natEq hcu_div - 𝔞 c * natEq hDu_div
    have hq_m : ∀ w : PTm n, Δk ⊢[PRAAx] dvd m (q * w) := fun w => dvd_mul' hm_pos w hm_dvd_q
    have hr_iff_c : Δk ⊢[PRAAx] Fm.iff (dvd m r₀) (dvd m c) := by
      refine .andI (.impI ?_) (.impI ?_)
      · have hdr : _ ⊢[PRAAx] dvd m (D * r₀) :=
          dvd_congr (mul_comm r₀ D) (dvd_mul' hm_pos.wk D Prf.hyp0)
        have hrhs := dvd_add' hm_pos.wk hdr (hq_m (quo (c * u) q * D)).wk
        exact dvd_sub' hm_pos.wk (dvd_congr hrel.wk.eqSymm hrhs) (hq_m (c * quo (D * u) q)).wk
      · have hcu : _ ⊢[PRAAx] dvd m (c * u) := dvd_mul' hm_pos.wk u Prf.hyp0
        exact dvd_sub' hm_pos.wk (dvd_congr (hcu_div.wk.eqTrans (add_comm _ _)) hcu)
          (hq_m (quo (c * u) q)).wk
    have hpair := pair_difference_multiple q (fstT t) (Common.one_le_of_pos hq_pos)
    have hm_pair : Δk ⊢[PRAAx] dvd m (zabs (ZT.ofNat c - numeratorOf t)) :=
      dvd_trans' hm_pos hq_pos hm_dvd_q hpair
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
