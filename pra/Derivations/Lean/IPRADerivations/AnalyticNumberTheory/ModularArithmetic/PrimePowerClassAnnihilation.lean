import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CyclicAdditiveSubgroups
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.InductTactics

/-! # Modular sum divisibility and prime-power class-number valuation annihilation

Provides reusable arithmetic lemmas connecting additive divisibility in `ℤ/Rℤ`
and `p`-adic valuations `Valuation.val p H` to `primePowerChar`:

1. Modular sum divisibility and additive cancellation:
   - `dvd_add_of_dvd`, `dvd_sum_of_bounded`, `dvd_of_dvd_add_right`
2. Prime-power cofactor stripping and valuation subtraction from `p^s ∣ H * c`:
   - `dvd_pow_mul_val_of_dvd_mul`
   - `dvd_pow_monus_val_of_dvd_mul`
   - `dvd_pow_of_dvd_val_add_mul`
   - `lt_val_of_dvd_pow_add_mul_not_dvd`
3. Specializations to `primePowerChar p s u`:
   - `primePowerChar_monus_val_eq_zero_of_dvd_mul`
   - `primePowerChar_eq_zero_of_dvd_val_add_mul`
   - `lt_val_of_dvd_mul_primePowerChar_ne_zero`

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (cof_eq cof_not_dvd dvd_of_exponent_le pw_val_pos val)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Modular sum divisibility and additive cancellation
-- ============================================================================

/-- If `R ∣ a` and `R ∣ b`, then `R ∣ (a + b)`. -/
theorem dvd_add_of_dvd {R a b : PTm n}
    (ha : Γ ⊢[PRAAx] dvd R a) (hb : Γ ⊢[PRAAx] dvd R b) :
    Γ ⊢[PRAAx] dvd R (a + b) := by
  have h1 := Division.rem_add_congr_all (x := a) (x' := zero) (y := b) (y' := zero)
    (ha.eqTrans (rem_zero R).eqSymm) (hb.eqTrans (rem_zero R).eqSymm)
  exact h1.eqTrans ((rem_of_eq (add_zero zero)).eqTrans (rem_zero R))

/-- If `R ∣ H(i, u)` for all `i < N`, then `R ∣ ∑_{i < N} H(i, u)`. -/
theorem dvd_sum_of_bounded (H : PTm 2) {R N u : PTm n}
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift R) (inst2 H (var 0) (Syn.shift u)))) :
    Γ ⊢[PRAAx] dvd R (ap2 (sumF H) N u) := by
  let P : Fm PTm (n + 1) := dvd (Syn.shift R) (ap2 (sumF H) (var 0) (Syn.shift u))
  have hP_inst : ∀ t : PTm n, P.subst (Syn.inst t) = dvd R (ap2 (sumF H) t u) := fun t => by
    simp only [P, dvd, rem, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
  have hbase : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    rw [hP_inst zero]
    exact (rem_of_eq (sum_zero H u)).eqTrans (rem_zero R)
  refine qfIndUpTo_of_eq N P trivial (hP_inst N) hbase ?_
  have hP_repl : P.subst (Syn.repl (succ (var 0))) =
      dvd (Syn.shift R) (ap2 (sumF H) (succ (var 0)) (Syn.shift u)) := by
    simp only [P, dvd, rem, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift, ConciseIPRA.PTm.subst_zero]
  rw [hP_repl]
  have hstep := sum_succ' (Γ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift)
    H (var 0) (Syn.shift u)
  have hih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      dvd (Syn.shift R) (ap2 (sumF H) (var 0) (Syn.shift u)) := Prf.hyp1
  have hall' : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        dvd (Syn.shift (Syn.shift R)) (inst2 H (var 0) (Syn.shift (Syn.shift u)))) := by
    have hs := Prf.shift hall
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, dvd, rem, Fm.subst_eq,
      subst_ap2, subst_inst2, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift,
      ConciseIPRA.PTm.subst_zero] at hs
    exact hs.wk.wk
  have hj : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    Prf.hyp0
  have hterm : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      dvd (Syn.shift R) (inst2 H (var 0) (Syn.shift u)) := by
    have ha := hall'.allE (var 0)
    simp only [Fm.subst_imp, subst_lt, dvd, rem, Fm.subst_eq, subst_ap2, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at ha
    exact ha.impE hj
  exact (rem_of_eq hstep).eqTrans (dvd_add_of_dvd hih hterm)

/-- Modular additive cancellation: if `1 ≤ R`, `R ∣ s`, and `R ∣ (a + s)`, then `R ∣ a`. -/
theorem dvd_of_dvd_add_right {R a s : PTm n}
    (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] dvd R s) (has : Γ ⊢[PRAAx] dvd R (a + s)) :
    Γ ⊢[PRAAx] dvd R a := by
  have hRpos := Common.pos_of_one_le hR
  have h1 := Division.rem_add_congr_all (x := a) (x' := rem a R) (y := s) (y' := zero)
    (Division.rem_idempotent hRpos).eqSymm (hs.eqTrans (rem_zero R).eqSymm)
  have h2 : Γ ⊢[PRAAx] rem (rem a R + zero) R ≐ rem a R :=
    (rem_of_eq (add_zero (rem a R))).eqTrans (Division.rem_idempotent hRpos)
  exact h2.eqSymm.eqTrans (h1.eqSymm.eqTrans has)

-- ============================================================================
-- Section 2: Prime-power cofactor stripping and valuation subtraction
-- ============================================================================

private theorem monus_eq_zero_of_le' {a b : PTm n} (hle : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus a b ≐ zero :=
  hle

private theorem monus_add_cancel_left' (a b : PTm n) :
    Γ ⊢[PRAAx] monus (a + b) a ≐ b := by
  have hle : Γ ⊢[PRAAx] le a (a + b) := le_of_eq_add (d := b) (.eqRefl (a + b))
  have h := eq_add_of_le hle
  exact add_left_cancel h.eqSymm

/-- Strip the prime-to-`p` cofactor of `H ≥ 1` from `p^s ∣ H * c`. -/
theorem dvd_pow_mul_val_of_dvd_mul {p s H c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] dvd (pw p s) (H * c)) :
    Γ ⊢[PRAAx] dvd (pw p s) (pw p (val p H) * c) := by
  have hp2 := hp.andE₁
  have hHpos := Common.pos_of_one_le hH
  let m' := quo H (pw p (val p H))
  have hcof : Γ ⊢[PRAAx] H * c ≐ m' * (pw p (val p H) * c) :=
    (congrMul (cof_eq (m := H) hp2) (.eqRefl c)).eqTrans (by ipra_ring)
  have hcop : Γ ⊢[PRAAx] gcd (pw p s) m' ≐ one :=
    coprime_pow_of_prime_not_dvd hp (cof_not_dvd hp2 hHpos)
  exact Gcd.gauss hcop (dvd_congr hcof hd)

/-- From `p^s ∣ H * c` with `p` prime and `H ≥ 1`, conclude `p^(s ∸ v_p(H)) ∣ c`
for every `s` (including `s ≤ v_p(H)`, where `p^0 = 1`). -/
theorem dvd_pow_monus_val_of_dvd_mul {p s H c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] dvd (pw p s) (H * c)) :
    Γ ⊢[PRAAx] dvd (pw p (monus s (val p H))) c := by
  have hdv := dvd_pow_mul_val_of_dvd_mul hp hH hd
  refine .orE (lt_or_le s (val p H)) ?_ ?_
  · have hm0 : (lt s (val p H) :: Γ) ⊢[PRAAx] monus s (val p H) ≐ zero :=
      monus_eq_zero_of_le' (le_of_lt Prf.hyp0)
    have hpow1 : (lt s (val p H) :: Γ) ⊢[PRAAx] pw p (monus s (val p H)) ≐ one :=
      (congrPw (.eqRefl p) hm0).eqTrans (pw_zero p)
    exact dvd_congr_left hpow1.eqSymm (dvd_of_multiple (one_mul c).eqSymm)
  · have hs_eq : (le (val p H) s :: Γ) ⊢[PRAAx] s ≐ val p H + monus s (val p H) :=
      eq_add_of_le Prf.hyp0
    have hpow_eq : (le (val p H) s :: Γ) ⊢[PRAAx]
        pw p s ≐ pw p (val p H) * pw p (monus s (val p H)) :=
      (congrPw (.eqRefl p) hs_eq).eqTrans (pw_add p (val p H) (monus s (val p H)))
    let q := quo (pw p (val p H) * c) (pw p s)
    have hmul : (le (val p H) s :: Γ) ⊢[PRAAx]
        pw p (val p H) * c ≐ pw p (val p H) * (pw p (monus s (val p H)) * q) :=
      (factor_of_dvd hdv.wk).eqTrans
        ((congrMul hpow_eq (.eqRefl q)).eqTrans (by ipra_ring))
    have hc : (le (val p H) s :: Γ) ⊢[PRAAx] c ≐ pw p (monus s (val p H)) * q :=
      Common.mul_cancel_eq (pw_val_pos (m := H) hp.andE₁.wk) hmul
    exact dvd_of_multiple hc

/-- From `p^(v_p(H) + t) ∣ H * c` with `p` prime and `H ≥ 1`, conclude `p^t ∣ c`. -/
theorem dvd_pow_of_dvd_val_add_mul {p t H c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] dvd (pw p (val p H + t)) (H * c)) :
    Γ ⊢[PRAAx] dvd (pw p t) c :=
  dvd_congr_left (congrPw (.eqRefl p) (monus_add_cancel_left' (val p H) t))
    (dvd_pow_monus_val_of_dvd_mul hp hH hd)

/-- Contrapositive valuation lower bound: if `p^(v + t) ∣ H * c` and `p^t ∤ c`,
then `v < v_p(H)` and `p^(v + 1) ∣ H`. -/
theorem lt_val_of_dvd_pow_add_mul_not_dvd {p v t H c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] dvd (pw p (v + t)) (H * c))
    (hnd : Γ ⊢[PRAAx] neg (dvd (pw p t) c)) :
    Γ ⊢[PRAAx] lt v (val p H) ⋏ dvd (pw p (succ v)) H := by
  have hlt : Γ ⊢[PRAAx] lt v (val p H) := by
    refine .orE (lt_or_le v (val p H)) Prf.hyp0 ?_
    have hle : (le (val p H) v :: Γ) ⊢[PRAAx] le (val p H + t) (v + t) :=
      Common.add_le_add Prf.hyp0 (le_refl t)
    have hvt := dvd_trans_all (Common.pw_dvd_of_le p hle) hd.wk
    exact .botE _ (hnd.wk.impE (dvd_pow_of_dvd_val_add_mul hp.wk hH.wk hvt))
  exact .andI hlt (dvd_of_exponent_le hlt)

-- ============================================================================
-- Section 3: Specializations to `primePowerChar p s u`
-- ============================================================================

/-- From `p^s ∣ H * primePowerChar p s u` (`p` prime, `H ≥ 1`, `gcd(p, u) = 1`),
the reduced character `primePowerChar p (s ∸ v_p(H)) u` vanishes identically. -/
theorem primePowerChar_monus_val_eq_zero_of_dvd_mul {p s H u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one)
    (hd : Γ ⊢[PRAAx] dvd (pw p s) (H * primePowerChar p s u)) :
    Γ ⊢[PRAAx] primePowerChar p (monus s (val p H)) u ≐ zero :=
  (primePowerChar_dvd_pow_iff hp (Common.monus_le_self s (val p H)) hu).mp
    (dvd_pow_monus_val_of_dvd_mul hp hH hd)

/-- From `p^(v_p(H) + t) ∣ H * primePowerChar p (v_p(H) + t) u`, conclude
`primePowerChar p t u ≐ zero`. -/
theorem primePowerChar_eq_zero_of_dvd_val_add_mul {p t H u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one)
    (hd : Γ ⊢[PRAAx] dvd (pw p (val p H + t)) (H * primePowerChar p (val p H + t) u)) :
    Γ ⊢[PRAAx] primePowerChar p t u ≐ zero := by
  have h := primePowerChar_monus_val_eq_zero_of_dvd_mul hp hH hu hd
  have hc := monus_add_cancel_left' (Γ := Γ) (val p H) t
  let φ : Fm PTm (n + 1) := primePowerChar (Syn.shift p) (var 0) (Syn.shift u) ≐ zero
  refine eqSubst1_of_eq φ ?_ ?_ hc h <;>
    simp only [φ, Fm.subst_eq, subst_primePowerChar, Syn.subst_inst_shift, Syn.subst_var,
      Syn.inst_zero, ConciseIPRA.PTm.subst_zero]

/-- Contrapositive class-number `p`-valuation lower bound from `primePowerChar`:
if `p^(v + t) ∣ H * primePowerChar p (v + t) u` and `primePowerChar p t u ≠ 0`,
then `v < v_p(H)` and `p^(v + 1) ∣ H`. -/
theorem lt_val_of_dvd_mul_primePowerChar_ne_zero {p v t H u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one)
    (hd : Γ ⊢[PRAAx] dvd (pw p (v + t)) (H * primePowerChar p (v + t) u))
    (hne : Γ ⊢[PRAAx] neg (primePowerChar p t u ≐ zero)) :
    Γ ⊢[PRAAx] lt v (val p H) ⋏ dvd (pw p (succ v)) H := by
  have hle_t : Γ ⊢[PRAAx] le t (v + t) := le_of_eq_add (d := v) (add_comm v t)
  have hnd : Γ ⊢[PRAAx] neg (dvd (pw p t) (primePowerChar p (v + t) u)) := by
    refine .impI ?_
    let Δ := dvd (pw p t) (primePowerChar p (v + t) u) :: Γ
    have hz : Δ ⊢[PRAAx] primePowerChar p t u ≐ zero :=
      (primePowerChar_dvd_pow_iff (Γ := Δ) (t := t) hp.wk hle_t.wk hu.wk).mp Prf.hyp0
    exact hne.wk.impE hz
  exact lt_val_of_dvd_pow_add_mul_not_dvd hp hH hd hnd

#print axioms dvd_add_of_dvd
#print axioms dvd_sum_of_bounded
#print axioms dvd_of_dvd_add_right
#print axioms dvd_pow_mul_val_of_dvd_mul
#print axioms dvd_pow_monus_val_of_dvd_mul
#print axioms dvd_pow_of_dvd_val_add_mul
#print axioms lt_val_of_dvd_pow_add_mul_not_dvd
#print axioms primePowerChar_monus_val_eq_zero_of_dvd_mul
#print axioms primePowerChar_eq_zero_of_dvd_val_add_mul
#print axioms lt_val_of_dvd_mul_primePowerChar_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
