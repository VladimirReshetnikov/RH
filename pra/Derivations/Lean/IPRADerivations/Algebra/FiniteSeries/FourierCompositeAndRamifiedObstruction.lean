import IPRADerivations.Algebra.FiniteSeries.FourierVisibleRank
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.GcdSubstitution

/-! # Composite-Modulus and Ramified Odd-`p` Quadratic-Polar Rank Obstructions

Formalizes the two open extensions of Theorem `fr:thm:obstruct` noted in
`sections/rh_field.tex` (lines 41 and 187: *"The argument extends to a composite modulus
by computing the span and the restricted pairing rank. It also gives a ramified test at
odd `p` using the polar form of the first quadratic coefficient, with its factor of two
accounted for"*):

1. **Section 1 (`SubgroupAndNegDoubleSeparation`)**:
   - `rem_mul_scale`: `rem (q * a) (q * H) = q * rem a H` for `1 ≤ q, 1 ≤ H`.
   - `separated_powers_of_multiple`: if `Z` has `separatedPowers p F R S Z (q * H)` with
     `1 ≤ q` and `1 ≤ H`, then `Z^q` has `separatedPowers p F R S (coeffPower p F R S Z q) H`.
   - `separated_powers_of_crt_exponent`: if `Z` has `separatedPowers p F R S Z (M * H)` and
     `e` satisfies `dvd M e` and `neg (dvd H e)` for prime `H`, then `Z^e` has
     `separatedPowers p F R S (coeffPower p F R S Z e) H`.
   - `separated_powers_neg_double`: for any odd prime `p ≥ 3` and any odd order `H ≥ 1`
     (`neg (dvd two H)`), negating an `H`-separated root `Z` via `coeffScale p F (pred p) Z`
     produces a `(2 * H)`-separated root in the exact same coefficient packet.

2. **Section 2 (`CompositeModulusObstruction`)**:
   - General composite multiple modulus `H_c = q * H` (`1 ≤ q`, prime `H`, `p ∤ H`,
     `H ∤ (p - 1)`): proves `composite_multiple_functional_not_rank_one`,
     `composite_multiple_first_visible_obstruction`, and
     `composite_multiple_prefix_obstruction` (valid even when `H ∣ q`, e.g. `H_c = H^2`).
   - Coprime composite modulus `H_c = M * H` (`1 ≤ M`, prime `H`, `H ∤ M`) restricted
     **strictly to true unit labels** `gcd u (M * H) ≐ one`, `gcd v (M * H) ≐ one`
     (`r0UnitSingleFormEq`): constructs CRT unit-coset lifts `u(x) < M * H` (`1 ≤ x < H`)
     satisfying `gcd (u(x)) (M * H) ≐ one`, splits `A₀ · Z^{p u(x) + u(y)}` into a fixed
     shifted scalar `(A₀ · Z^{(p+1) c e_M})` times `(Z^{e_H})^{p x + y}`, and proves
     `composite_unit_label_first_visible_obstruction`,
     `composite_unit_label_prefix_obstruction`, and the unconditional `p = 3, H_c = 10`
     unit-label stress test `four_site_composite_unit_prefix_obstruction_p3_H10`.

3. **Section 3 (`RamifiedQuadraticPolarObstruction`)**:
   - Exact quadratic polar bilinear identity `r0_quadratic_polar_identity` in
     `R₀ = 𝔽_p[X]/(X^I)`: `a (L_u + L_v)^2 - a L_u^2 - a L_v^2 = 2 · a · L_u · L_v`.
   - Leading-order factorization and first visible coordinate of `2 · a · L_u · L_v` at
     degree `s + 2 t` (`r0_ramified_polar_factor`, `r0_ramified_polar_below_zero`,
     `r0_ramified_polar_leading_coord`).
   - Ramified odd-`p` (`p ≥ 3`) first-visible-coefficient obstruction
     `ramified_polar_first_visible_obstruction`, prefix specialization
     `ramified_polar_prefix_obstruction`, composite unit-label ramified obstruction
     `ramified_composite_unit_label_obstruction`, and unconditional 4-site `p = 3, H = 5`
     ramified stress test `four_site_ramified_polar_prefix_obstruction_p3_H5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Foundations.ChineseRemainder
  (rem_eq_of_eq eq_add_quo_of_rem_eq rem_mul_right_congr rem_mul_congr_both rem_pow_congr
   crt_exists_at crt_unique_at gcd_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate
  (rem_add_congr rem_add_mul sum_congr_mod)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation generator_relation_lt)
open MonicCoefficients (unit_basis monic_unit_action)

/-! ## Section 1: Subgroup Powers, CRT Exponents, and Odd-Double Root Separation -/

section SubgroupAndNegDoubleSeparation

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem congrPw {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pw a₁ b₁ ≐ pw a₂ b₂ :=
  congrAp2 powF hb ha

omit [Coefficients] in
private theorem congrFst {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by ipra_rw [h] using [subst_fstT]

omit [Coefficients] in
private theorem congrSnd {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by ipra_rw [h] using [subst_sndT]

omit [Coefficients] in
private theorem up_zero {n m : ℕ} (σ : Fin n → PTm m) : Syn.up σ 0 = var 0 := rfl
omit [Coefficients] in
private theorem up_succ {n m : ℕ} (σ : Fin n → PTm m) (i : Fin n) :
    Syn.up σ i.succ = Syn.shift (σ i) := rfl
omit [Coefficients] in
private theorem fin1_eq {k : ℕ} : (1 : Fin (k + 2)) = Fin.succ 0 := rfl

omit [Coefficients] in
private theorem shift_le_fm (a b : PTm n) : (le a b).shift = le (Syn.shift a) (Syn.shift b) := by
  simp only [Fm.shift, subst_le]; rfl

omit [Coefficients] in
private theorem shift_lt_fm (a b : PTm n) : (lt a b).shift = lt (Syn.shift a) (Syn.shift b) := by
  simp only [Fm.shift, subst_lt]; rfl

omit [Coefficients] in
private theorem shift_eq_fm (a b : PTm n) : (a ≐ b).shift = (Syn.shift a ≐ Syn.shift b) := by
  simp only [Fm.shift, Fm.subst_eq]; rfl

omit [Coefficients] in
private theorem shift_prime (p : PTm n) : (prime p).shift = prime (Syn.shift p) :=
  subst_prime _ p

omit [Coefficients] in
private theorem prime_two_local : Γ ⊢[PRAAx] prime (two : PTm n) := by
  refine .andI (le_refl two) (.allI (.impI (.impI ?_)))
  have hsh2 : Syn.shift (two : PTm n) = two := by
    simp only [Syn.shift, two, one, PTm.subst_succ, PTm.subst_zero]
  rw [hsh2]
  exact le_lt_absurd _ Prf.hyp1 Prf.hyp0

omit [Coefficients] in
private theorem shift_le_one {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift a) := by
  have h1 : (le one a).shift = le one (Syn.shift a) := by
    simp only [Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero]; rfl
  exact h1 ▸ h.shift

omit [Coefficients] in
private theorem shift_le_two {a : PTm n} (h : Γ ⊢[PRAAx] le two a) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift a) := by
  have h1 : (le two a).shift = le two (Syn.shift a) := by
    simp only [Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero]; rfl
  exact h1 ▸ h.shift

omit [Coefficients] in
private theorem shift_le_three {a : PTm n} (h : Γ ⊢[PRAAx] le three a) :
    Γ.map Fm.shift ⊢[PRAAx] le three (Syn.shift a) := by
  have h1 : (le three a).shift = le three (Syn.shift a) := by
    simp only [Fm.shift, subst_le, three, two, one, PTm.subst_succ, PTm.subst_zero]; rfl
  exact h1 ▸ h.shift

omit [Coefficients] in
private theorem shift_one_tm : Syn.shift (one : PTm n) = one := by
  simp only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]
omit [Coefficients] in
private theorem shift_two_tm : Syn.shift (two : PTm n) = two := by
  simp only [Syn.shift, two, one, PTm.subst_succ, PTm.subst_zero]
omit [Coefficients] in
private theorem shift_zero_tm : Syn.shift (zero : PTm n) = zero := PTm.subst_zero _
omit [Coefficients] in
private theorem shift_add_tm (a b : PTm n) : Syn.shift (a + b) = Syn.shift a + Syn.shift b :=
  PTm.subst_add _ a b
omit [Coefficients] in
private theorem shift_mul_tm (a b : PTm n) : Syn.shift (a * b) = Syn.shift a * Syn.shift b :=
  PTm.subst_mul _ a b
omit [Coefficients] in
private theorem shift_rem_tm (a b : PTm n) :
    Syn.shift (rem a b) = rem (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]
omit [Coefficients] in
private theorem shift_entry_tm (S i : PTm n) :
    Syn.shift (entry S i) = entry (Syn.shift S) (Syn.shift i) := by
  simp only [Syn.shift, subst_entry]
omit [Coefficients] in
private theorem shift_pair_tm (a b : PTm n) :
    Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_pairT]
omit [Coefficients] in
private theorem shift_pw_tm (b e : PTm n) :
    Syn.shift (pw b e) = pw (Syn.shift b) (Syn.shift e) := by
  simp only [Syn.shift, pw, subst_ap2]

omit [Coefficients] in
private theorem rem_idem {p a : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (rem a p) p ≐ rem a p := by
  have hp_pos := Common.pos_of_one_le hp
  exact (Division.div_mod_of_lt hp_pos (div_mod_at hp_pos).andE₂).andE₂

omit [Coefficients] in
private theorem rem_self_zero (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem p p ≐ zero := by
  have hp_pos := Common.pos_of_one_le hp
  have h0p : Γ ⊢[PRAAx] lt zero p :=
    lt_congr (.eqRefl zero) hp_pos.eqSymm (Order.lt_succ_of_le (zero_le (pred p)))
  exact (div_mod_unique_at hp_pos (by ipra_ring : Γ ⊢[PRAAx] p ≐ p * one + zero) h0p).andE₂

omit [Coefficients] in
private theorem mul_ge_one {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := by
  have h1 : Γ ⊢[PRAAx] le (one * one) (a * one) := mul_le_mul_right one ha
  have h2 : Γ ⊢[PRAAx] le (a * one) (a * b) := mul_le_mul_left a hb
  exact le_congr (one_mul one) (.eqRefl _) (le_trans h1 h2)

omit [Coefficients] in
private theorem mul_lt_mul_pos_left {q a b : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hab : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (q * a) (q * b) := by
  have h1 : Γ ⊢[PRAAx] le (q * succ a) (q * b) := mul_le_mul_left q hab
  have h2 : Γ ⊢[PRAAx] le (q * a + one) (q * a + q) := add_le_add_left (q * a) hq
  have heq1 : Γ ⊢[PRAAx] succ (q * a) ≐ q * a + one := succ_eq_add_one (q * a)
  have heq2 : Γ ⊢[PRAAx] q * a + q ≐ q * succ a := by ipra_ring
  exact le_trans (le_congr heq1.eqSymm heq2 h2) h1

omit [Coefficients] in
/-- Scaling both dividend and modulus by `q ≥ 1` scales the remainder:
`rem (q * a) (q * H) = q * rem a H`. -/
theorem rem_mul_scale (q H a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rem (q * a) (q * H) ≐ q * rem a H := by
  have hH_pos := Common.pos_of_one_le hH
  have hqH_pos := Common.pos_of_one_le (mul_ge_one hq hH)
  have hdiv := div_mod_at (x := a) hH_pos
  have heq : Γ ⊢[PRAAx] q * a ≐ (q * H) * quo a H + q * rem a H :=
    (congrMul (.eqRefl q) hdiv.andE₁).eqTrans (by ipra_ring)
  have hlt : Γ ⊢[PRAAx] lt (q * rem a H) (q * H) := mul_lt_mul_pos_left hq hdiv.andE₂
  exact (div_mod_unique_at hqH_pos heq hlt).andE₂

/-- Subgroup separation for any composite multiple modulus `q * H` (`1 ≤ q`, `1 ≤ H`):
if `Z` has `separatedPowers p F R S Z (q * H)`, then `Z^q` has `separatedPowers` of order `H`. -/
theorem separated_powers_of_multiple (p F R S Z q H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z (q * H)) :
    Γ ⊢[PRAAx] separatedPowers p F R S (coeffPower p F R S Z q) H := by
  have hperiod : Γ ⊢[PRAAx] coeffPower p F R S (coeffPower p F R S Z q) H ≐ coeffUnit p F R S :=
    (coeff_power_mul p F R S Z q H hp hF hR).eqSymm.eqTrans hsep.andE₁
  refine .andI hperiod (.allI (.impI (.impI ?_)))
  ipra_scope k sh Δ1 shifting [p, F, R, S, Z, q, H]
  have hkH : Δ1 ⊢[PRAAx] lt k H' := Prf.hyp1
  have hkne : Δ1 ⊢[PRAAx] neg (k ≐ zero) := Prf.hyp0
  have hp' : Δ1 ⊢[PRAAx] le two p' := (shift_le_two hp).wk.wk
  have hF' : Δ1 ⊢[PRAAx] le one F' := (shift_le_one hF).wk.wk
  have hq' : Δ1 ⊢[PRAAx] le one q' := (shift_le_one hq).wk.wk
  have hH' : Δ1 ⊢[PRAAx] le one H' := (shift_le_one hH).wk.wk
  have hR' : Δ1 ⊢[PRAAx] lt R' (pw p' F') := by
    have hs := hR.shift; rw [shift_lt_fm, shift_pw_tm] at hs; exact hs.wk.wk
  have hsep' : Δ1 ⊢[PRAAx] separatedPowers p' F' R' S' Z' (q' * H') := by
    have hs := hsep.shift
    simp only [Fm.shift, subst_separatedPowers, PTm.subst_mul] at hs
    exact hs.wk.wk
  have hk1 : Δ1 ⊢[PRAAx] le one k := by
    refine .orE (zero_or_succ k) (.botE _ (hkne.wk.impE Prf.hyp0)) ?_
    exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
  have hqk_ge1 : Δ1 ⊢[PRAAx] le one (q' * k) := mul_ge_one hq' hk1
  have hqk_lt : Δ1 ⊢[PRAAx] lt (q' * k) (q' * H') := mul_lt_mul_pos_left hq' hkH
  have hqH_pos := Common.pos_of_one_le (mul_ge_one hq' hH')
  have hrem_qk : Δ1 ⊢[PRAAx] rem (q' * k) (q' * H') ≐ q' * k :=
    (Division.div_mod_of_lt hqH_pos hqk_lt).andE₂
  have hne_rem : Δ1 ⊢[PRAAx] neg (rem (q' * k) (q' * H') ≐ zero) := by
    refine .impI ?_
    have hqk0 : _ ⊢[PRAAx] q' * k ≐ zero := hrem_qk.wk.eqSymm.eqTrans Prf.hyp0
    exact succ_ne_zero ((Common.pos_of_one_le hqk_ge1.wk).eqSymm.eqTrans hqk0)
  have hsp := (separated_power p' F' R' S' Z' (q' * H') (q' * k) hp' hF' hR'
    (mul_ge_one hq' hH') hsep' hne_rem).andE₂
  have hpow : Δ1 ⊢[PRAAx] coeffPower p' F' R' S' (coeffPower p' F' R' S' Z' q') k ≐
      coeffPower p' F' R' S' Z' (q' * k) :=
    (coeff_power_mul p' F' R' S' Z' q' k hp' hF' hR').eqSymm
  have hZq_sh : Syn.shift (coeffPower p F R S Z q) = coeffPower p' F' R' S' Z' q' := by
    dsimp only [p', F', R', S', Z', q', sh]
    simp only [Syn.shift, subst_coeffPower]
  rw [hZq_sh]
  ipra_rw [hpow] using [subst_separatedFromOne]
  exact hsp

/-- CRT-idempotent subgroup separation: if `Z` has `separatedPowers p F R S Z (M * H)` (`1 ≤ M`,
prime `H`), and `e` satisfies `dvd M e` and `neg (dvd H e)`, then `Z^e` has `separatedPowers`
of prime order `H`. -/
theorem separated_powers_of_crt_exponent (p F R S Z M H e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] prime H)
    (hdvdM : Γ ⊢[PRAAx] dvd M e) (hndH : Γ ⊢[PRAAx] neg (dvd H e))
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z (M * H)) :
    Γ ⊢[PRAAx] separatedPowers p F R S (coeffPower p F R S Z e) H := by
  have hM_pos := Common.pos_of_one_le hM
  have hH1 := le_trans Common.one_le_two hH.andE₁
  have he_eq : Γ ⊢[PRAAx] e ≐ M * quo e M :=
    (div_mod_at (x := e) hM_pos).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hdvdM).eqTrans (add_zero _))
  have heH_eq : Γ ⊢[PRAAx] e * H ≐ (M * H) * quo e M :=
    (congrMul he_eq (.eqRefl H)).eqTrans (by ipra_ring)
  have hperiod : Γ ⊢[PRAAx] coeffPower p F R S (coeffPower p F R S Z e) H ≐ coeffUnit p F R S := by
    refine (coeff_power_mul p F R S Z e H hp hF hR).eqSymm.eqTrans ?_
    refine (coeff_power_congr p F R S (.eqRefl Z) heH_eq).eqTrans ?_
    refine (coeff_power_mul p F R S Z (M * H) (quo e M) hp hF hR).eqTrans ?_
    exact (coeff_power_congr p F R S hsep.andE₁ (.eqRefl _)).eqTrans
      (coeff_unit_power p F R S (quo e M) hp hF hR)
  refine .andI hperiod (.allI (.impI (.impI ?_)))
  ipra_scope k sh Δ1 shifting [p, F, R, S, Z, M, H, e]
  have hkH : Δ1 ⊢[PRAAx] lt k H' := Prf.hyp1
  have hkne : Δ1 ⊢[PRAAx] neg (k ≐ zero) := Prf.hyp0
  have hp' : Δ1 ⊢[PRAAx] le two p' := (shift_le_two hp).wk.wk
  have hF' : Δ1 ⊢[PRAAx] le one F' := (shift_le_one hF).wk.wk
  have hM' : Δ1 ⊢[PRAAx] le one M' := (shift_le_one hM).wk.wk
  have hH' : Δ1 ⊢[PRAAx] prime H' := (shift_prime H ▸ hH.shift).wk.wk
  have hH1' : Δ1 ⊢[PRAAx] le one H' := le_trans Common.one_le_two hH'.andE₁
  have hR' : Δ1 ⊢[PRAAx] lt R' (pw p' F') := by
    have hs := hR.shift; rw [shift_lt_fm, shift_pw_tm] at hs; exact hs.wk.wk
  have hndH' : Δ1 ⊢[PRAAx] neg (dvd H' e') := by
    have hs := hndH.shift
    simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_zero] at hs
    exact hs.wk.wk
  have hsep' : Δ1 ⊢[PRAAx] separatedPowers p' F' R' S' Z' (M' * H') := by
    have hs := hsep.shift
    simp only [Fm.shift, subst_separatedPowers, PTm.subst_mul] at hs
    exact hs.wk.wk
  have hne_rem : Δ1 ⊢[PRAAx] neg (rem (e' * k) (M' * H') ≐ zero) := by
    refine .impI ?_
    let Δ2 : List (Fm PTm (n + 1)) := (rem (e' * k) (M' * H') ≐ zero) :: Δ1
    have hM'_2 : Δ2 ⊢[PRAAx] le one M' := hM'.wk
    have hH1'_2 : Δ2 ⊢[PRAAx] le one H' := hH1'.wk
    have hMH_pos := Common.pos_of_one_le (mul_ge_one hM'_2 hH1'_2)
    have hH_pos := Common.pos_of_one_le hH1'_2
    have hek_eq : Δ2 ⊢[PRAAx] e' * k ≐ H' * (M' * quo (e' * k) (M' * H')) + zero :=
      (div_mod_at (x := e' * k) hMH_pos).andE₁.eqTrans
        ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (by ipra_ring))
    have h0H : Δ2 ⊢[PRAAx] lt zero H' :=
      lt_congr (.eqRefl zero) hH_pos.eqSymm (Order.lt_succ_of_le (zero_le _))
    have hdvd_ek : Δ2 ⊢[PRAAx] dvd H' (e' * k) :=
      (div_mod_unique_at hH_pos hek_eq h0H).andE₂
    refine .orE (euclid_lemma_at hH'.wk hdvd_ek) (hndH'.wk.wk.impE Prf.hyp0) ?_
    have hrem_k : (dvd H' k :: Δ2) ⊢[PRAAx] k ≐ zero :=
      (Division.div_mod_of_lt hH_pos.wk hkH.wk.wk).andE₂.eqSymm.eqTrans Prf.hyp0
    exact hkne.wk.wk.impE hrem_k
  have hsp := (separated_power p' F' R' S' Z' (M' * H') (e' * k) hp' hF' hR'
    (mul_ge_one hM' hH1') hsep' hne_rem).andE₂
  have hpow : Δ1 ⊢[PRAAx] coeffPower p' F' R' S' (coeffPower p' F' R' S' Z' e') k ≐
      coeffPower p' F' R' S' Z' (e' * k) :=
    (coeff_power_mul p' F' R' S' Z' e' k hp' hF' hR').eqSymm
  have hZe_sh : Syn.shift (coeffPower p F R S Z e) = coeffPower p' F' R' S' Z' e' := by
    dsimp only [p', F', R', S', Z', e', sh]
    simp only [Syn.shift, subst_coeffPower]
  rw [hZe_sh]
  ipra_rw [hpow] using [subst_separatedFromOne]
  exact hsp

private theorem coeff_scale_rem_congr [ModularCoefficients]
    (p F a b V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hab : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] coeffScale p F a V ≐ coeffScale p F b V := by
  have hp_pos := Common.pos_of_one_le hp
  have hred : ∀ (c : PTm n), Γ ⊢[PRAAx] coeffScale p F c V ≐ coeffScale p F (rem c p) V := by
    intro c
    have hc := (div_mod_at (x := c) hp_pos).andE₁
    have hmul_dvd : Γ ⊢[PRAAx] dvd p (p * quo c p) := by
      have h0p : Γ ⊢[PRAAx] lt zero p :=
        lt_congr (.eqRefl zero) hp_pos.eqSymm (Order.lt_succ_of_le (zero_le _))
      exact (div_mod_unique_at hp_pos
        (by ipra_ring : Γ ⊢[PRAAx] p * quo c p ≐ p * quo c p + zero) h0p).andE₂
    have hz := ModularCoefficients.coeff_scale_dvd p F (p * quo c p) V hp hmul_dvd
    refine (coeff_scale_congr_scalar p F V hc).eqTrans ?_
    refine (scalar_add_vec p F (p * quo c p) (rem c p) V hp).eqTrans ?_
    exact (sum_congr p F hz (.eqRefl _)).eqTrans
      (coeff_zero_add_of_red p F _ hp (coeff_scale_one_scale p F (rem c p) V hp))
  exact (hred a).eqTrans ((coeff_scale_congr_scalar p F V hab).eqTrans (hred b).eqSymm)

private theorem coeff_power_scale_nat [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F R S c Z m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffScale p F c Z) m ≐
      coeffScale p F (pw c m) (coeffPower p F R S Z m) := by
  have hp1 := le_trans Common.one_le_two hp
  ipra_induct m using [subst_coeffPower, subst_coeffScale, pw, subst_ap2]
  · have hunit := monic_unit_action p F R S (coeffUnit p F R S) hp hF hR
    have h1 := (unit_square p F R S hp hF hR).eqSymm.eqTrans hunit
    exact (coeff_power_zero p F R S _).eqTrans
      (h1.eqTrans ((coeff_scale_congr_scalar p F _ (pw_zero c).eqSymm).eqTrans
        (scalar_right_congr p F (pw c zero) (coeff_power_zero p F R S Z).eqSymm)))
  · ipra_step [ih] with [hp, hp1, hF, hR] using [subst_coeffPower, subst_coeffScale, pw, subst_ap2]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    refine (coeff_scale_product _ _ _ _ _ _ _ _ hp1 hF).eqTrans ?_
    exact (coeff_scale_congr_scalar _ _ _ (pw_succ (Syn.shift c) (var 0)).eqSymm).eqTrans
      (scalar_right_congr _ _ _ (coeff_power_succ _ _ _ _ _ _).eqSymm)

omit [Coefficients] in
private theorem rem_pred_sq_one_of_two_le {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (pw (pred p) two) p ≐ rem one p := by
  have hp1 := le_trans Common.one_le_two hp
  have hp_pos := Common.pos_of_one_le hp1
  have hp_eq : Γ ⊢[PRAAx] p ≐ succ (succ (monus p two)) :=
    (eq_add_of_le hp).eqTrans (by ipra_ring)
  have hpred : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred hp_eq).eqTrans (pred_succ _)
  have hpw2 : Γ ⊢[PRAAx] pw (pred p) two ≐ pred p * pred p :=
    (pw_succ (pred p) one).eqTrans (congrMul ((pw_succ (pred p) zero).eqTrans
      ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _))) (.eqRefl _))
  refine rem_eq_of_eq hp_pos (k₁ := zero) (k₂ := monus p two) ?_
  have hsq : Γ ⊢[PRAAx] pred p * pred p + p * zero ≐
      one + succ (succ (monus p two)) * monus p two :=
    (congrAdd (congrMul hpred hpred) (.eqRefl _)).eqTrans (by ipra_ring)
  exact (congrAdd hpw2 (.eqRefl _)).eqTrans
    (hsq.eqTrans (congrAdd (.eqRefl one) (congrMul hp_eq.eqSymm (.eqRefl _))))

omit [Coefficients] in
private theorem odd_decomp {m : PTm n} (hnd : Γ ⊢[PRAAx] neg (dvd two m)) :
    Γ ⊢[PRAAx] m ≐ two * quo m two + one := by
  have h2_pos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
    Common.pos_of_one_le Common.one_le_two
  have hdiv := div_mod_at (x := m) h2_pos
  refine .orE (zero_or_succ (rem m two)) (.botE _ (hnd.wk.impE Prf.hyp0)) ?_
  let Δ := (rem m two ≐ succ (pred (rem m two))) :: Γ
  have hlt2 : Δ ⊢[PRAAx] lt (succ (pred (rem m two))) two :=
    lt_congr Prf.hyp0 (.eqRefl two) hdiv.andE₂.wk
  have hle0 : Δ ⊢[PRAAx] le (pred (rem m two)) zero :=
    Order.le_of_lt_succ (Order.le_of_lt_succ hlt2)
  have hpred0 : Δ ⊢[PRAAx] pred (rem m two) ≐ zero := le_antisymm hle0 (zero_le _)
  have hrem1 : Δ ⊢[PRAAx] rem m two ≐ one := Prf.hyp0.eqTrans (congrSucc hpred0)
  exact hdiv.andE₁.wk.eqTrans (congrAdd (.eqRefl _) hrem1)

/-- For any odd prime `p ≥ 3` and any odd order `H ≥ 1` (`2 ∤ H`), negating a separated
`H`-th root `Z` (`coeffScale p F (pred p) Z`) produces a separated `(2 * H)`-th root
in the exact same coefficient packet. -/
theorem separated_powers_neg_double [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F R S Z H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hp3 : Γ ⊢[PRAAx] le three p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hH1 : Γ ⊢[PRAAx] le one H) (hH_odd : Γ ⊢[PRAAx] neg (dvd two H))
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z H) :
    Γ ⊢[PRAAx] separatedPowers p F R S (coeffScale p F (pred p) Z) (two * H) := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  let W := coeffScale p F (pred p) Z
  have hunit_red : Γ ⊢[PRAAx] coeffScale p F one (coeffUnit p F R S) ≐ coeffUnit p F R S :=
    ((unit_square p F R S hp2 hF hR).eqSymm.eqTrans
      (monic_unit_action p F R S (coeffUnit p F R S) hp2 hF hR)).eqSymm
  have hperiod : Γ ⊢[PRAAx] coeffPower p F R S W (two * H) ≐ coeffUnit p F R S := by
    have h1 := coeff_power_scale_nat p F R S (pred p) Z (two * H) hp2 hF hR
    have hZ2H : Γ ⊢[PRAAx] coeffPower p F R S Z (two * H) ≐ coeffUnit p F R S :=
      (coeff_power_congr p F R S (.eqRefl Z) (mul_comm two H)).eqTrans
        ((coeff_power_mul p F R S Z H two hp2 hF hR).eqTrans
          ((coeff_power_congr p F R S hsep.andE₁ (.eqRefl two)).eqTrans
            (coeff_unit_power p F R S two hp2 hF hR)))
    have hpw_rem : Γ ⊢[PRAAx] rem (pw (pred p) (two * H)) p ≐ rem one p :=
      (congrAp2 remF (pw_pow (pred p) two H).eqSymm (.eqRefl p)).eqTrans
        ((rem_pow_congr hp_pos (rem_pred_sq_one_of_two_le hp2) H).eqTrans
          (congrAp2 remF (pw_base_one H) (.eqRefl p)))
    exact h1.eqTrans ((scalar_right_congr p F _ hZ2H).eqTrans
      ((coeff_scale_rem_congr p F _ one _ hp1 hpw_rem).eqTrans hunit_red))
  refine .andI hperiod (.allI (.impI (.impI ?_)))
  ipra_scope k sh Δ1 shifting [p, F, R, S, Z, H]
  have hk_lt : Δ1 ⊢[PRAAx] lt k (two * H') := by
    have hs : Syn.shift (two * H) = two * H' := by
      dsimp only [H', sh]; rw [shift_mul_tm, shift_two_tm]
    exact hs ▸ Prf.hyp1
  have hkne : Δ1 ⊢[PRAAx] neg (k ≐ zero) := Prf.hyp0
  have hp' : Δ1 ⊢[PRAAx] prime p' := (shift_prime p ▸ hp.shift).wk.wk
  have hp3' : Δ1 ⊢[PRAAx] le three p' := (shift_le_three hp3).wk.wk
  have hp2' := hp'.andE₁
  have hp1' := le_trans Common.one_le_two hp2'
  have hp_pos' := Common.pos_of_one_le hp1'
  have hF' : Δ1 ⊢[PRAAx] le one F' := (shift_le_one hF).wk.wk
  have hR' : Δ1 ⊢[PRAAx] lt R' (pw p' F') := by
    have hs := hR.shift; rw [shift_lt_fm, shift_pw_tm] at hs; exact hs.wk.wk
  have hH1' : Δ1 ⊢[PRAAx] le one H' := (shift_le_one hH1).wk.wk
  have hH_pos' := Common.pos_of_one_le hH1'
  have hH_odd' : Δ1 ⊢[PRAAx] neg (dvd two H') := by
    have hs := hH_odd.shift
    simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      two, one, PTm.subst_succ, PTm.subst_zero] at hs
    exact hs.wk.wk
  have hsep' : Δ1 ⊢[PRAAx] separatedPowers p' F' R' S' Z' H' := by
    have hs := hsep.shift; simp only [Fm.shift, subst_separatedPowers] at hs; exact hs.wk.wk
  have hW_sh : Syn.shift W = coeffScale p' F' (pred p') Z' := by
    dsimp only [W, p', F', Z', sh]
    simp only [Syn.shift, subst_coeffScale, PTm.subst_pred]
  rw [hW_sh]
  let W' := coeffScale p' F' (pred p') Z'
  have hk1 : Δ1 ⊢[PRAAx] le one k := by
    refine .orE (zero_or_succ k) (.botE _ (hkne.wk.impE Prf.hyp0)) ?_
    exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
  refine .orE (zero_or_succ (rem k H')) ?_ ?_
  · let ΔA := (rem k H' ≐ zero) :: Δ1
    have hk_div : ΔA ⊢[PRAAx] k ≐ H' * quo k H' :=
      (div_mod_at (x := k) hH_pos'.wk).andE₁.eqTrans
        ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
    have hq_ge1 : ΔA ⊢[PRAAx] le one (quo k H') := by
      refine .orE (zero_or_succ (quo k H')) ?_ ?_
      · have hk0 : ((quo k H' ≐ zero) :: ΔA) ⊢[PRAAx] k ≐ zero :=
          hk_div.wk.eqTrans ((congrMul (.eqRefl H') Prf.hyp0).eqTrans (mul_zero H'))
        exact .botE _ (hkne.wk.wk.impE hk0)
      · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
    have hq_lt2 : ΔA ⊢[PRAAx] lt (quo k H') two := by
      refine .orE (lt_or_le (quo k H') two) Prf.hyp0 ?_
      have hge : (le two (quo k H') :: ΔA) ⊢[PRAAx] le (two * H') k :=
        le_congr (mul_comm H' two) hk_div.wk.eqSymm (mul_le_mul_left H' Prf.hyp0)
      exact le_lt_absurd _ hge hk_lt.wk.wk
    have hq_eq1 : ΔA ⊢[PRAAx] quo k H' ≐ one :=
      le_antisymm (Order.le_of_lt_succ hq_lt2) hq_ge1
    have hk_eq_H : ΔA ⊢[PRAAx] k ≐ H' :=
      hk_div.eqTrans ((congrMul (.eqRefl H') hq_eq1).eqTrans (Common.mul_one_right H'))
    have hH_odd_A : ΔA ⊢[PRAAx] neg (dvd two H') := hH_odd'.wk
    have hH_dec := odd_decomp hH_odd_A
    have hpw_odd : ΔA ⊢[PRAAx] rem (pw (pred p') H') p' ≐ rem (pred p') p' := by
      have hp1_split : ΔA ⊢[PRAAx] pw (pred p') H' ≐
          pw (pw (pred p') two) (quo H' two) * pred p' :=
        (congrPw (.eqRefl _) hH_dec).eqTrans
          ((pw_add (pred p') (two * quo H' two) one).eqTrans
            (congrMul (pw_pow (pred p') two (quo H' two)).eqSymm (pw_one (pred p'))))
      have hpow1 : ΔA ⊢[PRAAx] rem (pw (pw (pred p') two) (quo H' two)) p' ≐ rem one p' :=
        (rem_pow_congr hp_pos'.wk (rem_pred_sq_one_of_two_le hp2'.wk) _).eqTrans
          (congrAp2 remF (pw_base_one _) (.eqRefl p'))
      exact (congrAp2 remF hp1_split (.eqRefl p')).eqTrans
        ((rem_mul_congr_both hp_pos'.wk hpow1 (.eqRefl _)).eqTrans
          (congrAp2 remF (one_mul (pred p')) (.eqRefl p')))
    have hWk_eq : ΔA ⊢[PRAAx] coeffPower p' F' R' S' W' k ≐
        coeffScale p' F' (pred p') (coeffUnit p' F' R' S') :=
      (coeff_power_congr p' F' R' S' (.eqRefl W') hk_eq_H).eqTrans
        ((coeff_power_scale_nat p' F' R' S' (pred p') Z' H' hp2'.wk hF'.wk hR'.wk).eqTrans
          ((scalar_right_congr p' F' _ hsep'.andE₁.wk).eqTrans
            (coeff_scale_rem_congr p' F' _ (pred p') _ hp1'.wk hpw_odd)))
    have hp_odd : ΔA ⊢[PRAAx] neg (dvd two p') := by
      have hp'_A : ΔA ⊢[PRAAx] prime p' := hp'.wk
      have hi := hp'_A.andE₂.allE two
      simp only [neg, dvd, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt,
        subst_ap2, two, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] at hi
      exact (hi.impE (le_refl two)).impE hp3'.wk
    have hp_dec := odd_decomp hp_odd
    have hpred_p : ΔA ⊢[PRAAx] pred p' ≐ two * quo p' two :=
      (congrPred hp_dec).eqTrans
        ((congrPred (succ_eq_add_one (two * quo p' two)).eqSymm).eqTrans (pred_succ _))
    let inv2 := succ (quo p' two)
    let D := coeffScale p' F' inv2 (coeffUnit p' F' R' S')
    have hinv2_rem : ΔA ⊢[PRAAx] rem (one + pred p' * inv2) p' ≐ rem inv2 p' := by
      refine rem_eq_of_eq hp_pos'.wk (k₁ := zero) (k₂ := quo p' two) ?_
      have h1 : ΔA ⊢[PRAAx] (one + (two * quo p' two) * inv2) + (two * quo p' two + one) * zero ≐
          inv2 + (two * quo p' two + one) * quo p' two := by
        dsimp only [inv2]; ipra_ring
      exact (congrAdd (congrAdd (.eqRefl one) (congrMul hpred_p (.eqRefl inv2)))
        (congrMul hp_dec (.eqRefl zero))).eqTrans
        (h1.eqTrans (congrAdd (.eqRefl inv2) (congrMul hp_dec.eqSymm (.eqRefl _))))
    have hunit_red' : ΔA ⊢[PRAAx] coeffScale p' F' one (coeffUnit p' F' R' S') ≐
        coeffUnit p' F' R' S' :=
      ((unit_square p' F' R' S' hp2'.wk hF'.wk hR'.wk).eqSymm.eqTrans
        (monic_unit_action p' F' R' S' _ hp2'.wk hF'.wk hR'.wk)).eqSymm
    have hmul_D : ΔA ⊢[PRAAx] coeffMul p' F' R' S' (coeffPower p' F' R' S' W' k) D ≐
        coeffScale p' F' (pred p' * inv2) (coeffUnit p' F' R' S') :=
      (mul_pair_congr p' F' R' S' hWk_eq (.eqRefl D)).eqTrans
        ((coeff_scale_product p' F' R' S' (pred p') inv2 _ _ hp1'.wk hF'.wk).eqTrans
          (scalar_right_congr p' F' _ (unit_square p' F' R' S' hp2'.wk hF'.wk hR'.wk)))
    have hD_eq : ΔA ⊢[PRAAx] D ≐ coeffAdd p' F' (coeffUnit p' F' R' S')
        (coeffMul p' F' R' S' (coeffPower p' F' R' S' W' k) D) := by
      have hR_sum : ΔA ⊢[PRAAx] coeffAdd p' F' (coeffUnit p' F' R' S')
          (coeffMul p' F' R' S' (coeffPower p' F' R' S' W' k) D) ≐ D :=
        (sum_congr p' F' hunit_red'.eqSymm hmul_D).eqTrans
          ((scalar_add_vec p' F' one (pred p' * inv2) _ hp1'.wk).eqSymm.eqTrans
            (coeff_scale_rem_congr p' F' _ inv2 _ hp1'.wk hinv2_rem))
      exact hR_sum.eqSymm
    refine Prf.exI D ?_
    simp only [Fm.subst_eq, subst_coeffAdd, subst_coeffUnit, subst_coeffMul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact hD_eq
  · let ΔB := (rem k H' ≐ succ (pred (rem k H'))) :: Δ1
    have hkne_H : ΔB ⊢[PRAAx] neg (rem k H' ≐ zero) :=
      .impI (succ_ne_zero (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
    have hH_odd_B : ΔB ⊢[PRAAx] neg (dvd two H') := hH_odd'.wk
    have hH_dec := odd_decomp hH_odd_B
    have hne_2k : ΔB ⊢[PRAAx] neg (rem (two * k) H' ≐ zero) := by
      refine .impI ?_
      let ΔC := (rem (two * k) H' ≐ zero) :: ΔB
      let m2 := succ (quo H' two)
      have hm1 : ΔC ⊢[PRAAx] rem ((two * k) * m2) H' ≐ zero :=
        (rem_mul_right_congr m2 hH_pos'.wk.wk (Prf.hyp0.eqTrans (rem_zero H').eqSymm)).eqTrans
          ((congrAp2 remF (zero_mul m2) (.eqRefl H')).eqTrans (rem_zero H'))
      have hm2 : ΔC ⊢[PRAAx] rem ((two * k) * m2) H' ≐ rem k H' := by
        refine rem_eq_of_eq hH_pos'.wk.wk (k₁ := zero) (k₂ := k) ?_
        have hid : ΔC ⊢[PRAAx] (two * k) * m2 + (two * quo H' two + one) * zero ≐
            k + (two * quo H' two + one) * k := by
          dsimp only [m2]; ipra_ring
        exact (congrAdd (.eqRefl _) (congrMul hH_dec.wk (.eqRefl zero))).eqTrans
          (hid.eqTrans (congrAdd (.eqRefl k) (congrMul hH_dec.wk.eqSymm (.eqRefl k))))
      exact hkne_H.wk.impE (hm2.eqSymm.eqTrans hm1)
    have hsp2 := (separated_power p' F' R' S' Z' H' (two * k) hp2'.wk hF'.wk hR'.wk hH1'.wk
      hsep'.wk hne_2k).andE₂
    have hWk_sq : ΔB ⊢[PRAAx] coeffMul p' F' R' S' (coeffPower p' F' R' S' W' k)
        (coeffPower p' F' R' S' W' k) ≐ coeffPower p' F' R' S' Z' (two * k) := by
      have hsc := coeff_power_scale_nat p' F' R' S' (pred p') Z' k (hp2'.wk : ΔB ⊢[PRAAx] _) (hF'.wk : ΔB ⊢[PRAAx] _) (hR'.wk : ΔB ⊢[PRAAx] _)
      have hkk : ΔB ⊢[PRAAx] k + k ≐ two * k := by ipra_ring
      have hpw_rem : ΔB ⊢[PRAAx] rem (pw (pred p') k * pw (pred p') k) p' ≐ rem one p' := by
        have hpeq : ΔB ⊢[PRAAx] pw (pred p') k * pw (pred p') k ≐ pw (pw (pred p') two) k :=
          (pw_add (pred p') k k).eqSymm.eqTrans
            ((congrPw (.eqRefl _) hkk).eqTrans (pw_pow (pred p') two k).eqSymm)
        exact (congrAp2 remF hpeq (.eqRefl p')).eqTrans
          ((rem_pow_congr hp_pos'.wk (rem_pred_sq_one_of_two_le hp2'.wk) k).eqTrans
            (congrAp2 remF (pw_base_one k) (.eqRefl p')))
      have h2k_pos : ΔB ⊢[PRAAx] two * k ≐ succ (pred (two * k)) :=
        Common.pos_of_one_le (mul_ge_one Common.one_le_two (hk1.wk : ΔB ⊢[PRAAx] _))
      have hZ2k_red : ΔB ⊢[PRAAx] coeffScale p' F' one (coeffPower p' F' R' S' Z' (two * k)) ≐
          coeffPower p' F' R' S' Z' (two * k) := by
        have hsucc : ΔB ⊢[PRAAx] coeffPower p' F' R' S' Z' (two * k) ≐
            coeffMul p' F' R' S' (coeffPower p' F' R' S' Z' (pred (two * k))) Z' :=
          (coeff_power_congr p' F' R' S' (.eqRefl Z') h2k_pos).eqTrans
            (coeff_power_succ p' F' R' S' Z' (pred (two * k)))
        exact (scalar_right_congr p' F' one hsucc).eqTrans
          ((one_product p' F' R' S' _ Z' hp1'.wk).eqTrans hsucc.eqSymm)
      exact (mul_pair_congr p' F' R' S' hsc hsc).eqTrans
        ((coeff_scale_product p' F' R' S' _ _ _ _ hp1'.wk hF'.wk).eqTrans
          ((scalar_right_congr p' F' _ ((coeff_power_add p' F' R' S' Z' k k hp2'.wk hF'.wk hR'.wk).eqSymm.eqTrans
            (coeff_power_congr p' F' R' S' (.eqRefl Z') hkk))).eqTrans
            ((coeff_scale_rem_congr p' F' _ one _ hp1'.wk hpw_rem).eqTrans hZ2k_red)))
    refine Prf.exE hsp2 ?_
    let D' : PTm (n + 1 + 1) := var 0
    let p2 := Syn.shift p'; let F2 := Syn.shift F'; let R2 := Syn.shift R'; let S2 := Syn.shift S'
    let Z2 := Syn.shift Z'; let k2 := Syn.shift k
    let W2 := coeffScale p2 F2 (pred p2) Z2
    let eqD' : Fm PTm (n + 1 + 1) := D' ≐ coeffAdd p2 F2 (coeffUnit p2 F2 R2 S2)
      (coeffMul p2 F2 R2 S2 (Syn.shift (coeffPower p' F' R' S' Z' (two * k))) D')
    let ΔE : List (Fm PTm (n + 1 + 1)) := eqD' :: ΔB.map Fm.shift
    have hp2'' : ΔE ⊢[PRAAx] le two p2 := (shift_le_two (hp2'.wk : ΔB ⊢[PRAAx] _)).wk
    have hp1'' : ΔE ⊢[PRAAx] le one p2 := le_trans Common.one_le_two hp2''
    have hF2'' : ΔE ⊢[PRAAx] le one F2 := (shift_le_one (hF'.wk : ΔB ⊢[PRAAx] _)).wk
    have hR2'' : ΔE ⊢[PRAAx] lt R2 (pw p2 F2) := by
      have hs := (hR'.wk : ΔB ⊢[PRAAx] _).shift; rw [shift_lt_fm, shift_pw_tm] at hs; exact hs.wk
    have hD'_eq : ΔE ⊢[PRAAx] D' ≐ coeffAdd p2 F2 (coeffUnit p2 F2 R2 S2)
        (coeffMul p2 F2 R2 S2 (coeffPower p2 F2 R2 S2 Z2 (two * k2)) D') := by
      have hs : Syn.shift (coeffPower p' F' R' S' Z' (two * k)) =
          coeffPower p2 F2 R2 S2 Z2 (two * k2) := by
        dsimp only [p2, F2, R2, S2, Z2, k2]
        simp only [Syn.shift, subst_coeffPower, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero]
      exact hs ▸ (Prf.hyp0 : ΔE ⊢[PRAAx] eqD')
    have hWk_sq2 : ΔE ⊢[PRAAx] coeffMul p2 F2 R2 S2 (coeffPower p2 F2 R2 S2 W2 k2)
        (coeffPower p2 F2 R2 S2 W2 k2) ≐ coeffPower p2 F2 R2 S2 Z2 (two * k2) := by
      have hs := hWk_sq.shift
      dsimp only [W'] at hs
      simp only [Fm.shift, Fm.subst_eq, subst_coeffMul, subst_coeffPower, subst_coeffScale,
        PTm.subst_pred, PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero] at hs
      exact hs.wk
    let Wk := coeffPower p2 F2 R2 S2 W2 k2
    let D := coeffAdd p2 F2 D' (coeffMul p2 F2 R2 S2 Wk D')
    have hmul_D : ΔE ⊢[PRAAx] coeffMul p2 F2 R2 S2 Wk D ≐
        coeffAdd p2 F2 (coeffMul p2 F2 R2 S2 Wk D')
          (coeffMul p2 F2 R2 S2 (coeffPower p2 F2 R2 S2 Z2 (two * k2)) D') :=
      (mul_add_vec p2 F2 R2 S2 Wk D' (coeffMul p2 F2 R2 S2 Wk D') hp1'').eqTrans
        (sum_congr p2 F2 (.eqRefl _)
          ((coeff_mul_assoc p2 F2 R2 S2 Wk Wk D' hp2'' hF2'' hR2'').eqSymm.eqTrans
            (mul_pair_congr p2 F2 R2 S2 hWk_sq2 (.eqRefl D'))))
    have hD_eq : ΔE ⊢[PRAAx] D ≐ coeffAdd p2 F2 (coeffUnit p2 F2 R2 S2)
        (coeffMul p2 F2 R2 S2 Wk D) := by
      have hR_sum : ΔE ⊢[PRAAx] coeffAdd p2 F2 (coeffUnit p2 F2 R2 S2)
          (coeffMul p2 F2 R2 S2 Wk D) ≐ D :=
        (sum_congr p2 F2 (.eqRefl _) hmul_D).eqTrans
          ((sum_congr p2 F2 (.eqRefl _) (add_comm_vec p2 F2 _ _)).eqTrans
            ((add_assoc_vec p2 F2 _ _ _ hp1'').eqSymm.eqTrans
              (sum_congr p2 F2 hD'_eq.eqSymm (.eqRefl _))))
      exact hR_sum.eqSymm
    have hex : ΔE ⊢[PRAAx] (separatedFromOne p' F' R' S' (coeffPower p' F' R' S' W' k)).shift := by
      dsimp only [separatedFromOne, W']
      simp only [Fm.shift, Fm.subst_ex, Fm.subst_eq, subst_coeffAdd, subst_coeffUnit,
        subst_coeffMul, subst_coeffPower, subst_coeffScale, PTm.subst_pred,
        Syn.subst_var, up_zero, Syn.subst_up_shift]
      refine Prf.exI D ?_
      simp only [Fm.subst_eq, subst_coeffAdd, subst_coeffUnit, subst_coeffMul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact hD_eq
    exact hex

end SubgroupAndNegDoubleSeparation

/-! ## Section 2: Composite-Modulus Single-Row and Unit-Label Rank Obstructions -/

section CompositeModulusObstruction

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledSeq (L_seq q H : PTm n) : PTm n :=
  sequence (entry (fstT (var 1)) (sndT (var 1) * var 0)) H (pairT L_seq q)
omit [Coefficients] in
ipra_subst scaledSeq [subst_sequence, subst_pairT]

omit [Coefficients] in
private theorem scaled_seq_at (L_seq q H u : PTm n) (hu : Γ ⊢[PRAAx] lt u H) :
    Γ ⊢[PRAAx] entry (scaledSeq L_seq q H) u ≐ entry L_seq (q * u) := by
  refine (sequence_decode _ hu).eqTrans ?_
  simp only [inst2, subst_entry, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair L_seq q) (congrMul (snd_pair L_seq q) (.eqRefl u))

/-- Composite-modulus (`H_c = q * H`, `1 ≤ q`) single-row `ℤ/p`-linear functional rank-1
obstruction: over primes `p, H` with `p ∤ H` and `H ∤ (p - 1)`, no `ℤ/p`-linear functional `f`
applied along a `(q * H)`-separated cyclic row `i ↦ A₀ · Z^i` can factor as a scalar rank-1
outer product `w · aSeq[x] · bSeq[y] (mod p)` on `1 ≤ x, y < q * H` once some `q`-multiple
index `q * r₀` (`r₀ < H`) survives modulo `p`. -/
theorem composite_multiple_functional_not_rank_one [ModularCoefficients]
    (f : PTm 2) (p F R S Z q H A₀ y r₀ w aSeq bSeq : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z (q * H))
    (hlin : Γ ⊢[PRAAx] linearFunctionalModP f p F y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (inst2 f (coeffMul p F R S A₀ (coeffPower p F R S Z (q * r₀))) y))) :
    Γ ⊢[PRAAx] neg (outerRowModP f p F R S Z (q * H) A₀ y w aSeq bSeq) := by
  have hp2 := hp.andE₁
  have hH1 := le_trans Common.one_le_two hH.andE₁
  let Zq := coeffPower p F R S Z q
  have hsep_q := separated_powers_of_multiple p F R S Z q H hp2 hF hR hq hH1 hsep
  have hpow_r₀ : Γ ⊢[PRAAx] coeffPower p F R S Zq r₀ ≐ coeffPower p F R S Z (q * r₀) :=
    (coeff_power_mul p F R S Z q r₀ hp2 hF hR).eqSymm
  have hnz_q : Γ ⊢[PRAAx] neg (dvd p (inst2 f (coeffMul p F R S A₀ (coeffPower p F R S Zq r₀)) y)) := by
    refine .impI ?_
    have heq := congrAp2 remF (congrInst2 f (mul_pair_congr p F R S (.eqRefl A₀) hpow_r₀) (.eqRefl y)) (.eqRefl p)
    exact hnz.wk.impE (heq.wk.eqSymm.eqTrans Prf.hyp0)
  have hnot := single_row_functional_not_rank_one f p F R S Zq H A₀ y r₀ w
    (scaledSeq aSeq q H) (scaledSeq bSeq q H)
    hp hH ndpH ndHp hF hR hsep_q hlin hr₀ hnz_q
  refine .impI (hnot.wk.impE (.allI (.impI (.impI ?_))))
  let Γ0 := outerRowModP f p F R S Z (q * H) A₀ y w aSeq bSeq :: Γ
  let Δ1 : List (Fm PTm (n + 1)) :=
    lt (var 0) (Syn.shift H) :: le one (var 0) :: Γ0.map Fm.shift
  refine .allI (.impI (.impI ?_))
  let sh2 : PTm n → PTm (n + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Δ2 : List (Fm PTm (n + 1 + 1)) :=
    lt (var 0) (sh2 H) :: le one (var 0) :: Δ1.map Fm.shift
  let wk2 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Δ2 ⊢[PRAAx] ψ.shift.shift) :=
    fun h => h.shift.wk.wk.shift.wk.wk
  let u : PTm (n + 1 + 1) := var 1
  let v : PTm (n + 1 + 1) := var 0
  have hu1 : Δ2 ⊢[PRAAx] le one u := by
    have hs := (Prf.hyp1 : Δ1 ⊢[PRAAx] le one (var 0)).shift
    simp only [Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var] at hs
    exact hs.wk.wk
  have huH : Δ2 ⊢[PRAAx] lt u (sh2 H) := by
    have hs := (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (var 0) (Syn.shift H)).shift
    simp only [Fm.shift, subst_lt, Syn.subst_var] at hs
    exact hs.wk.wk
  have hv1 : Δ2 ⊢[PRAAx] le one v := Prf.hyp1
  have hvH : Δ2 ⊢[PRAAx] lt v (sh2 H) := Prf.hyp0
  have hp2_0 : Γ0 ⊢[PRAAx] le two p := hp2.wk
  have hF_0 : Γ0 ⊢[PRAAx] le one F := hF.wk
  have hR_0 : Γ0 ⊢[PRAAx] lt R (pw p F) := hR.wk
  have hq_0 : Γ0 ⊢[PRAAx] le one q := hq.wk
  have hH1_0 : Γ0 ⊢[PRAAx] le one H := hH1.wk
  have hp2_2 : Δ2 ⊢[PRAAx] le two (sh2 p) := (shift_le_two (shift_le_two hp2_0).wk.wk).wk.wk
  have hF1_2 : Δ2 ⊢[PRAAx] le one (sh2 F) := (shift_le_one (shift_le_one hF_0).wk.wk).wk.wk
  have hR_2 : Δ2 ⊢[PRAAx] lt (sh2 R) (pw (sh2 p) (sh2 F)) := by
    have hs := wk2 hR_0; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hq_2 : Δ2 ⊢[PRAAx] le one (sh2 q) := (shift_le_one (shift_le_one hq_0).wk.wk).wk.wk
  have hH1_2 : Δ2 ⊢[PRAAx] le one (sh2 H) := (shift_le_one (shift_le_one hH1_0).wk.wk).wk.wk
  have hout2 : Δ2 ⊢[PRAAx] outerRowModP f (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 q * sh2 H) (sh2 A₀) (sh2 y) (sh2 w) (sh2 aSeq) (sh2 bSeq) := by
    have hs := wk2 (Prf.hyp0 : Γ0 ⊢[PRAAx] outerRowModP f p F R S Z (q * H) A₀ y w aSeq bSeq)
    have h_sp := hs; simp only [sh2, Fm.shift, subst_outerRowModP, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have hqu1 : Δ2 ⊢[PRAAx] le one (sh2 q * u) := mul_ge_one hq_2 hu1
  have hquH : Δ2 ⊢[PRAAx] lt (sh2 q * u) (sh2 q * sh2 H) := mul_lt_mul_pos_left hq_2 huH
  have hqv1 : Δ2 ⊢[PRAAx] le one (sh2 q * v) := mul_ge_one hq_2 hv1
  have hqvH : Δ2 ⊢[PRAAx] lt (sh2 q * v) (sh2 q * sh2 H) := mul_lt_mul_pos_left hq_2 hvH
  have h1 := hout2.allE (sh2 q * u)
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
    subst_inst2, subst_coeffMul, subst_coeffPower, subst_entry, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := ((h1.impE hqu1).impE hquH).allE (sh2 q * v)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
    subst_inst2, subst_coeffMul, subst_coeffPower, subst_entry, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  have hinst := (h2.impE hqv1).impE hqvH
  have hrem_sc : Δ2 ⊢[PRAAx] rem (sh2 q * u + sh2 q * v) (sh2 q * sh2 H) ≐
      sh2 q * rem (u + v) (sh2 H) :=
    (congrAp2 remF (by ipra_ring : Δ2 ⊢[PRAAx] sh2 q * u + sh2 q * v ≐ sh2 q * (u + v))
      (.eqRefl _)).eqTrans (rem_mul_scale (sh2 q) (sh2 H) (u + v) hq_2 hH1_2)
  have hpow_eq : Δ2 ⊢[PRAAx] coeffPower (sh2 p) (sh2 F) (sh2 R) (sh2 S)
      (coeffPower (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 Z) (sh2 q)) (rem (u + v) (sh2 H)) ≐
      coeffPower (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 Z)
        (rem (sh2 q * u + sh2 q * v) (sh2 q * sh2 H)) :=
    (coeff_power_mul (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 Z) (sh2 q) (rem (u + v) (sh2 H))
      hp2_2 hF1_2 hR_2).eqSymm.eqTrans
      (coeff_power_congr (sh2 p) (sh2 F) (sh2 R) (sh2 S) (.eqRefl (sh2 Z)) hrem_sc.eqSymm)
  have ha_sc := scaled_seq_at (sh2 aSeq) (sh2 q) (sh2 H) u huH
  have hb_sc := scaled_seq_at (sh2 bSeq) (sh2 q) (sh2 H) v hvH
  have hfin : Δ2 ⊢[PRAAx]
      rem (inst2 f (coeffMul (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 A₀)
          (coeffPower (sh2 p) (sh2 F) (sh2 R) (sh2 S)
            (coeffPower (sh2 p) (sh2 F) (sh2 R) (sh2 S) (sh2 Z) (sh2 q)) (rem (u + v) (sh2 H))))
        (sh2 y)) (sh2 p) ≐
      rem (sh2 w * entry (scaledSeq (sh2 aSeq) (sh2 q) (sh2 H)) u *
        entry (scaledSeq (sh2 bSeq) (sh2 q) (sh2 H)) v) (sh2 p) :=
    (congrAp2 remF (congrInst2 f (mul_pair_congr (sh2 p) (sh2 F) (sh2 R) (sh2 S)
      (.eqRefl (sh2 A₀)) hpow_eq) (.eqRefl (sh2 y))) (.eqRefl (sh2 p))).eqTrans
      (hinst.eqTrans (congrAp2 remF (congrMul (congrMul (.eqRefl (sh2 w)) ha_sc.eqSymm) hb_sc.eqSymm)
        (.eqRefl (sh2 p))))
  have h_sp := hfin; simp only [Zq, sh2, u, v, Syn.shift, subst_coeffPower, subst_scaledSeq] at h_sp ⊢; exact h_sp

/-- Composite-modulus (`H_c = q * H`, `1 ≤ q`) first-visible-coefficient obstruction:
over primes `p, H` with `p ∤ H` and `H ∤ (p - 1)`, no single form `a · L_u^p · L_v` in
`R₀ = 𝔽_p[X]/(X^I)` can match `φ(A₀ · Z^{p u + v}, y)` on `1 ≤ u, v < q * H` once some
`q`-multiple exponent `q * r₀` (`r₀ < H`) has a nonzero coordinate `k₀ < I` modulo `p`. -/
theorem composite_multiple_first_visible_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z q H A₀ I S₁ y a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hI : Γ ⊢[PRAAx] le two I)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z (q * H))
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
      (coeffPower p G R S Z (q * r₀))) y) k₀))) :
    Γ ⊢[PRAAx] neg (r0SingleFormEq φ p G R S Z (q * H) A₀ I S₁ y a L_seq) := by
  have hp2 := hp.andE₁
  have hH1 := le_trans Common.one_le_two hH.andE₁
  let Zq := coeffPower p G R S Z q
  have hsep_q := separated_powers_of_multiple p G R S Z q H hp2 hG hR hq hH1 hsep
  have hpow_r₀ : Γ ⊢[PRAAx] coeffPower p G R S Zq r₀ ≐ coeffPower p G R S Z (q * r₀) :=
    (coeff_power_mul p G R S Z q r₀ hp2 hG hR).eqSymm
  have hnz_q : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
      (coeffPower p G R S Zq r₀)) y) k₀)) := by
    refine .impI ?_
    have heq := congrAp2 remF (entry_congr (congrInst2 φ (mul_pair_congr p G R S (.eqRefl A₀) hpow_r₀)
      (.eqRefl y)) (.eqRefl k₀)) (.eqRefl p)
    exact hnz.wk.impE (heq.wk.eqSymm.eqTrans Prf.hyp0)
  have hnot := first_visible_coefficient_obstruction φ p G R S Zq H A₀ I S₁ y a
    (scaledSeq L_seq q H) r₀ k₀ hp hH ndpH ndHp hG hR hI hsep_q hlin hr₀ hk₀ hnz_q
  refine .impI (hnot.wk.impE (.allI (.impI (.impI ?_))))
  let Γ0 := r0SingleFormEq φ p G R S Z (q * H) A₀ I S₁ y a L_seq :: Γ
  let Δ1 : List (Fm PTm (n + 1)) :=
    lt (var 0) (Syn.shift H) :: le one (var 0) :: Γ0.map Fm.shift
  refine .allI (.impI (.impI ?_))
  let sh2 : PTm n → PTm (n + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Δ2 : List (Fm PTm (n + 1 + 1)) :=
    lt (var 0) (sh2 H) :: le one (var 0) :: Δ1.map Fm.shift
  let wk2 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Δ2 ⊢[PRAAx] ψ.shift.shift) :=
    fun h => h.shift.wk.wk.shift.wk.wk
  let u : PTm (n + 1 + 1) := var 1
  let v : PTm (n + 1 + 1) := var 0
  have hu1 : Δ2 ⊢[PRAAx] le one u := by
    have hs := (Prf.hyp1 : Δ1 ⊢[PRAAx] le one (var 0)).shift
    simp only [Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var] at hs
    exact hs.wk.wk
  have huH : Δ2 ⊢[PRAAx] lt u (sh2 H) := by
    have hs := (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (var 0) (Syn.shift H)).shift
    simp only [Fm.shift, subst_lt, Syn.subst_var] at hs
    exact hs.wk.wk
  have hv1 : Δ2 ⊢[PRAAx] le one v := Prf.hyp1
  have hvH : Δ2 ⊢[PRAAx] lt v (sh2 H) := Prf.hyp0
  have hp2_0 : Γ0 ⊢[PRAAx] le two p := hp2.wk
  have hG_0 : Γ0 ⊢[PRAAx] le one G := hG.wk
  have hR_0 : Γ0 ⊢[PRAAx] lt R (pw p G) := hR.wk
  have hq_0 : Γ0 ⊢[PRAAx] le one q := hq.wk
  have hH1_0 : Γ0 ⊢[PRAAx] le one H := hH1.wk
  have hp2_2 : Δ2 ⊢[PRAAx] le two (sh2 p) := (shift_le_two (shift_le_two hp2_0).wk.wk).wk.wk
  have hG1_2 : Δ2 ⊢[PRAAx] le one (sh2 G) := (shift_le_one (shift_le_one hG_0).wk.wk).wk.wk
  have hR_2 : Δ2 ⊢[PRAAx] lt (sh2 R) (pw (sh2 p) (sh2 G)) := by
    have hs := wk2 hR_0; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hq_2 : Δ2 ⊢[PRAAx] le one (sh2 q) := (shift_le_one (shift_le_one hq_0).wk.wk).wk.wk
  have hH1_2 : Δ2 ⊢[PRAAx] le one (sh2 H) := (shift_le_one (shift_le_one hH1_0).wk.wk).wk.wk
  have heq2 : Δ2 ⊢[PRAAx] r0SingleFormEq φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 q * sh2 H) (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) := by
    have hs := wk2 (Prf.hyp0 : Γ0 ⊢[PRAAx] r0SingleFormEq φ p G R S Z (q * H) A₀ I S₁ y a L_seq)
    have h_sp := hs; simp only [sh2, Fm.shift, subst_r0SingleFormEq, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have hqu1 : Δ2 ⊢[PRAAx] le one (sh2 q * u) := mul_ge_one hq_2 hu1
  have hquH : Δ2 ⊢[PRAAx] lt (sh2 q * u) (sh2 q * sh2 H) := mul_lt_mul_pos_left hq_2 huH
  have hqv1 : Δ2 ⊢[PRAAx] le one (sh2 q * v) := mul_ge_one hq_2 hv1
  have hqvH : Δ2 ⊢[PRAAx] lt (sh2 q * v) (sh2 q * sh2 H) := mul_lt_mul_pos_left hq_2 hvH
  have h1 := heq2.allE (sh2 q * u)
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale,
    subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2, PTm.subst_add,
    PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := ((h1.impE hqu1).impE hquH).allE (sh2 q * v)
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale, subst_coeffMul,
    subst_coeffPower, subst_entry, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  have hinst := (h2.impE hqv1).impE hqvH
  have hrem_sc : Δ2 ⊢[PRAAx] rem (sh2 p * (sh2 q * u) + sh2 q * v) (sh2 q * sh2 H) ≐
      sh2 q * rem (sh2 p * u + v) (sh2 H) :=
    (congrAp2 remF (by ipra_ring : Δ2 ⊢[PRAAx] sh2 p * (sh2 q * u) + sh2 q * v ≐
      sh2 q * (sh2 p * u + v)) (.eqRefl _)).eqTrans
      (rem_mul_scale (sh2 q) (sh2 H) (sh2 p * u + v) hq_2 hH1_2)
  have hpow_eq : Δ2 ⊢[PRAAx] coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S)
      (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 q)) (rem (sh2 p * u + v) (sh2 H)) ≐
      coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
        (rem (sh2 p * (sh2 q * u) + sh2 q * v) (sh2 q * sh2 H)) :=
    (coeff_power_mul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 q) (rem (sh2 p * u + v) (sh2 H))
      hp2_2 hG1_2 hR_2).eqSymm.eqTrans
      (coeff_power_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 Z)) hrem_sc.eqSymm)
  have hu_sc := scaled_seq_at (sh2 L_seq) (sh2 q) (sh2 H) u huH
  have hv_sc := scaled_seq_at (sh2 L_seq) (sh2 q) (sh2 H) v hvH
  have hL_eq : Δ2 ⊢[PRAAx] coeffScale (sh2 p) (sh2 I) one
      (coeffMul (sh2 p) (sh2 I) zero (sh2 S₁) (sh2 a)
        (coeffMul (sh2 p) (sh2 I) zero (sh2 S₁)
          (coeffPower (sh2 p) (sh2 I) zero (sh2 S₁)
            (entry (scaledSeq (sh2 L_seq) (sh2 q) (sh2 H)) u) (sh2 p))
          (entry (scaledSeq (sh2 L_seq) (sh2 q) (sh2 H)) v))) ≐
      coeffScale (sh2 p) (sh2 I) one
        (coeffMul (sh2 p) (sh2 I) zero (sh2 S₁) (sh2 a)
          (coeffMul (sh2 p) (sh2 I) zero (sh2 S₁)
            (coeffPower (sh2 p) (sh2 I) zero (sh2 S₁) (entry (sh2 L_seq) (sh2 q * u)) (sh2 p))
            (entry (sh2 L_seq) (sh2 q * v)))) :=
    scalar_right_congr (sh2 p) (sh2 I) one (mul_pair_congr (sh2 p) (sh2 I) zero (sh2 S₁)
      (.eqRefl (sh2 a)) (mul_pair_congr (sh2 p) (sh2 I) zero (sh2 S₁)
        (coeff_power_congr (sh2 p) (sh2 I) zero (sh2 S₁) hu_sc (.eqRefl (sh2 p))) hv_sc))
  have hR_eq : Δ2 ⊢[PRAAx] coeffScale (sh2 p) (sh2 I) one
      (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S)
          (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 q))
          (rem (sh2 p * u + v) (sh2 H)))) (sh2 y)) ≐
      coeffScale (sh2 p) (sh2 I) one
        (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
          (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
            (rem (sh2 p * (sh2 q * u) + sh2 q * v) (sh2 q * sh2 H)))) (sh2 y)) :=
    scalar_right_congr (sh2 p) (sh2 I) one (congrInst2 φ
      (mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 A₀)) hpow_eq) (.eqRefl (sh2 y)))
  have hfin := hL_eq.eqTrans (hinst.eqTrans hR_eq.eqSymm)
  have h_sp := hfin; simp only [Zq, sh2, u, v, Syn.shift, subst_coeffPower, subst_scaledSeq] at h_sp ⊢; exact h_sp

/-- Composite-modulus (`H_c = q * H`, `1 ≤ q`) prefix-truncation rank obstruction. -/
theorem composite_multiple_prefix_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p G R S Z q H A₀ I S₁ a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hI : Γ ⊢[PRAAx] le two I) (hIG : Γ ⊢[PRAAx] le I G)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z (q * H))
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G R S A₀ (coeffPower p G R S Z (q * r₀))) (pairT p I)) k₀))) :
    Γ ⊢[PRAAx] neg (r0SingleFormEq prefixMapBody p G R S Z (q * H) A₀ I S₁ (pairT p I) a L_seq) :=
  composite_multiple_first_visible_obstruction prefixMapBody p G R S Z q H A₀ I S₁ (pairT p I) a
    L_seq r₀ k₀ hp hH ndpH ndHp hq hG hR hI hsep
    (prefix_linear_vec_map p G I (le_trans Common.one_le_two hp.andE₁) hIG) hr₀ hk₀ hnz

/-- Equality in `R₀ = 𝔽_p[X]/(X^I)` between a rank-1 single form `a · L_u^p · L_v` and
`φ(A₀ · Z^(p u + v), y)` asserted **strictly on true unit labels** `1 ≤ u, v < Hc` with
`gcd u Hc ≐ one` and `gcd v Hc ≐ one` (`sections/rh_field.tex` line 20). -/
def r0UnitSingleFormEq (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift Hc) ⟶
    gcd (var 0) (Syn.shift Hc) ≐ one ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift Hc)) ⟶
      gcd (var 0) (Syn.shift (Syn.shift Hc)) ≐ one ⟶
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
          (Syn.shift (Syn.shift a))
          (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
              (entry (Syn.shift (Syn.shift L_seq)) (var 1)) (Syn.shift (Syn.shift p)))
            (entry (Syn.shift (Syn.shift L_seq)) (var 0)))) ≐
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (inst2 φ (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift A₀))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
              (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Z))
              (rem (Syn.shift (Syn.shift p) * var 1 + var 0) (Syn.shift (Syn.shift Hc)))))
          (Syn.shift (Syn.shift y)))))
private theorem subst_r0UnitSingleFormEq {m k : ℕ} (σ : Fin m → PTm k)
    (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq : PTm m) :
    (r0UnitSingleFormEq φ p G R S Z Hc A₀ I S₁ y a L_seq).subst σ =
      r0UnitSingleFormEq φ (Syn.subst σ p) (Syn.subst σ G) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ Z) (Syn.subst σ Hc) (Syn.subst σ A₀) (Syn.subst σ I) (Syn.subst σ S₁)
        (Syn.subst σ y) (Syn.subst σ a) (Syn.subst σ L_seq) := by
  simp only [r0UnitSingleFormEq, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_coeffScale, subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2,
    subst_gcd, one, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.shift_var, fin1_eq, up_zero, up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem r0_unit_single_form_at (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq u v : PTm n)
    (heq : Γ ⊢[PRAAx] r0UnitSingleFormEq φ p G R S Z Hc A₀ I S₁ y a L_seq)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u Hc) (hug : Γ ⊢[PRAAx] gcd u Hc ≐ one)
    (hv1 : Γ ⊢[PRAAx] le one v) (hvH : Γ ⊢[PRAAx] lt v Hc) (hvg : Γ ⊢[PRAAx] gcd v Hc ≐ one) :
    Γ ⊢[PRAAx] coeffScale p I one (coeffMul p I zero S₁ a
        (coeffMul p I zero S₁ (coeffPower p I zero S₁ (entry L_seq u) p) (entry L_seq v))) ≐
      coeffScale p I one (inst2 φ (coeffMul p G R S A₀
        (coeffPower p G R S Z (rem (p * u + v) Hc))) y) := by
  unfold r0UnitSingleFormEq at heq
  have h1 := heq.allE u
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale,
    subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2, subst_gcd,
    PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq,
    up_zero, up_succ, Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := (((h1.impE hu1).impE huH).impE hug).allE v
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale, subst_coeffMul,
    subst_coeffPower, subst_entry, subst_inst2, subst_ap2, subst_gcd, PTm.subst_add,
    PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h2
  exact ((h2.impE hv1).impE hvH).impE hvg

omit [Coefficients] in
private theorem dvd_chain {d' a b : PTm n}
    (hab : Γ ⊢[PRAAx] dvd (succ d') a) (hbc : Γ ⊢[PRAAx] dvd a b)
    (ha_pos : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] dvd (succ d') b := by
  have ea := eq_of_dvd hab
  have eb := eq_of_dvd (dvd_congr_left ha_pos hbc)
  refine dvd_of_eq (w := quo a (succ d') * quo b (succ (pred a))) ?_
  exact eb.eqTrans ((congrMul (ha_pos.eqSymm.eqTrans ea) (.eqRefl _)).eqTrans (mul_assoc _ _ _))

omit [Coefficients] in
private theorem coprime_of_coprime_mul_left {u M H : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hc : Γ ⊢[PRAAx] gcd u (M * H) ≐ one) :
    Γ ⊢[PRAAx] gcd u M ≐ one := by
  have hu_pos := Common.pos_of_one_le hu
  have hg := gcd_pos (B := M) hu_pos
  have hd := gcd_dvd_at hg
  have hd1 := dvd_congr_left hg hd.andE₁
  have hd2 := dvd_congr_left hg hd.andE₂
  have hdMH : Γ ⊢[PRAAx] dvd (succ (pred (gcd u M))) (M * H) := dvd_mul H hd2
  have hd1_one := dvd_congr hc (gcd_greatest_at hd1 hdMH)
  have hle1 : Γ ⊢[PRAAx] le (gcd u M) one :=
    le_congr hg.eqSymm (.eqRefl one) (dvd_le hd1_one (Common.pos_of_one_le (le_refl one)))
  have h1le : Γ ⊢[PRAAx] le one (gcd u M) :=
    le_congr (.eqRefl one) hg.eqSymm (Order.lt_succ_of_le (zero_le _))
  exact le_antisymm hle1 h1le

omit [Coefficients] in
private theorem coprime_of_rem_eq {u u₀ M : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hM : Γ ⊢[PRAAx] le one M)
    (hrem : Γ ⊢[PRAAx] rem u M ≐ rem u₀ M) (hc : Γ ⊢[PRAAx] gcd u₀ M ≐ one) :
    Γ ⊢[PRAAx] gcd u M ≐ one := by
  have hu_pos := Common.pos_of_one_le hu
  have hM_pos := Common.pos_of_one_le hM
  have hg := gcd_pos (B := M) hu_pos
  have hd := gcd_dvd_at hg
  have hd1 := dvd_congr_left hg hd.andE₁
  have hd2 := dvd_congr_left hg hd.andE₂
  have hbal := eq_add_quo_of_rem_eq hM_pos hrem
  have hsum : Γ ⊢[PRAAx] dvd (succ (pred (gcd u M))) (u₀ + M * quo u M) :=
    dvd_congr hbal (dvd_add hd1 (dvd_mul (quo u₀ M) hd2))
  have hdu₀ : Γ ⊢[PRAAx] dvd (succ (pred (gcd u M))) u₀ :=
    dvd_sub hsum (dvd_mul (quo u M) hd2)
  have hd_one := dvd_congr hc (gcd_greatest_at hdu₀ hd2)
  have hle1 : Γ ⊢[PRAAx] le (gcd u M) one :=
    le_congr hg.eqSymm (.eqRefl one) (dvd_le hd_one (Common.pos_of_one_le (le_refl one)))
  have h1le : Γ ⊢[PRAAx] le one (gcd u M) :=
    le_congr (.eqRefl one) hg.eqSymm (Order.lt_succ_of_le (zero_le _))
  exact le_antisymm hle1 h1le

omit [Coefficients] in
private theorem coprime_prime_right {u H : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hH : Γ ⊢[PRAAx] prime H) (hnd : Γ ⊢[PRAAx] neg (dvd H u)) :
    Γ ⊢[PRAAx] gcd u H ≐ one := by
  have hu_pos := Common.pos_of_one_le hu
  have hg := gcd_pos (B := H) hu_pos
  have hd := gcd_dvd_at hg
  refine .orE (zero_or_succ (pred (gcd u H))) ?_ ?_
  · exact hg.wk.eqTrans (congrSucc Prf.hyp0)
  · let Δ := (pred (gcd u H) ≐ succ (pred (pred (gcd u H)))) :: Γ
    have hg2 : Δ ⊢[PRAAx] le two (gcd u H) :=
      le_of_eq_add (d := pred (pred (gcd u H)))
        (hg.wk.eqTrans ((congrSucc Prf.hyp0).eqTrans (by ipra_ring)))
    have hg_eq_H : Δ ⊢[PRAAx] gcd u H ≐ H :=
      prime_eq_of_dvd hH.wk hg2 hd.andE₂.wk
    exact .botE _ (hnd.wk.impE (dvd_congr_left hg_eq_H hd.andE₁.wk))

omit [Coefficients] in
private theorem coprime_mul_right {u M H : PTm n}
    (hu : Γ ⊢[PRAAx] le one u)
    (hM : Γ ⊢[PRAAx] gcd u M ≐ one) (hH : Γ ⊢[PRAAx] gcd u H ≐ one) :
    Γ ⊢[PRAAx] gcd u (M * H) ≐ one := by
  have hu_pos := Common.pos_of_one_le hu
  let g := gcd u (M * H)
  have hg := gcd_pos (B := M * H) hu_pos
  have hgd := gcd_dvd_at hg
  have hgd1 := dvd_congr_left hg hgd.andE₁
  have hgd2 := dvd_congr_left hg hgd.andE₂
  have hgM : Γ ⊢[PRAAx] gcd g M ≐ one := by
    have hk := gcd_pos (B := M) hg
    have hkd := gcd_dvd_at hk
    have hkd1 := dvd_congr_left hk hkd.andE₁
    have hkd2 := dvd_congr_left hk hkd.andE₂
    have hku : Γ ⊢[PRAAx] dvd (succ (pred (gcd g M))) u :=
      dvd_chain hkd1 hgd.andE₁ hg
    have hkd_one := dvd_congr hM (gcd_greatest_at hku hkd2)
    have hle1 : Γ ⊢[PRAAx] le (gcd g M) one :=
      le_congr hk.eqSymm (.eqRefl one) (dvd_le hkd_one (Common.pos_of_one_le (le_refl one)))
    have h1le : Γ ⊢[PRAAx] le one (gcd g M) :=
      le_congr (.eqRefl one) hk.eqSymm (Order.lt_succ_of_le (zero_le _))
    exact le_antisymm hle1 h1le
  let X := Bezout.cur one zero (succ M) g M
  let Y := Bezout.cur zero one (succ M) g M
  have hdH : Γ ⊢[PRAAx] dvd (succ (pred g)) H := by
    refine .orE (bezout_at g M) ?_ ?_
    · let Γb1 : List (Fm PTm n) := (gcd g M + Y * M ≐ X * g) :: Γ
      have h1 : Γb1 ⊢[PRAAx] (one + Y * M) * H ≐ (X * g) * H :=
        congrMul ((congrAdd hgM.wk (.eqRefl (Y * M))).eqSymm.eqTrans Prf.hyp0) (.eqRefl H)
      have h2 : Γb1 ⊢[PRAAx] (one + Y * M) * H ≐ H + (M * H) * Y := by ipra_ring
      have h3 : Γb1 ⊢[PRAAx] (X * g) * H ≐ succ (pred g) * (X * H) :=
        (congrMul (congrMul (.eqRefl X) hg.wk) (.eqRefl H)).eqTrans (by ipra_ring)
      have hb : Γb1 ⊢[PRAAx] H + (M * H) * Y ≐ succ (pred g) * (X * H) :=
        h2.eqSymm.eqTrans (h1.eqTrans h3)
      exact dvd_sub (dvd_congr hb.eqSymm (dvd_mul (X * H) (dvd_self (pred g))))
        (dvd_mul Y hgd2.wk)
    · let Γb2 : List (Fm PTm n) := (gcd g M + X * g ≐ Y * M) :: Γ
      have h1 : Γb2 ⊢[PRAAx] (one + X * g) * H ≐ (Y * M) * H :=
        congrMul ((congrAdd hgM.wk (.eqRefl (X * g))).eqSymm.eqTrans Prf.hyp0) (.eqRefl H)
      have h2 : Γb2 ⊢[PRAAx] (one + X * g) * H ≐ H + succ (pred g) * (X * H) :=
        (congrMul (congrAdd (.eqRefl one) (congrMul (.eqRefl X) hg.wk)) (.eqRefl H)).eqTrans
          (by ipra_ring)
      have hb : Γb2 ⊢[PRAAx] H + succ (pred g) * (X * H) ≐ (M * H) * Y :=
        h2.eqSymm.eqTrans (h1.eqTrans (by ipra_ring))
      exact dvd_sub (dvd_congr hb.eqSymm (dvd_mul Y hgd2.wk))
        (dvd_mul (X * H) (dvd_self (pred g)))
  have hd_one := dvd_congr hH (gcd_greatest_at hgd1 hdH)
  have hle1 : Γ ⊢[PRAAx] le g one :=
    le_congr hg.eqSymm (.eqRefl one) (dvd_le hd_one (Common.pos_of_one_le (le_refl one)))
  have h1le : Γ ⊢[PRAAx] le one g :=
    le_congr (.eqRefl one) hg.eqSymm (Order.lt_succ_of_le (zero_le _))
  exact le_antisymm hle1 h1le

omit [Coefficients] in
private theorem rem_mod_factor_left {M H z : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rem (rem z (M * H)) M ≐ rem z M := by
  have hM_pos := Common.pos_of_one_le hM
  have hMH_pos := Common.pos_of_one_le (mul_ge_one hM hH)
  refine rem_eq_of_eq hM_pos (k₁ := H * quo z (M * H)) (k₂ := zero) ?_
  have hd := (div_mod_at (x := z) hMH_pos).andE₁
  exact (by ipra_ring : Γ ⊢[PRAAx] rem z (M * H) + M * (H * quo z (M * H)) ≐
    (M * H) * quo z (M * H) + rem z (M * H)).eqTrans (hd.eqSymm.eqTrans (by ipra_ring))

omit [Coefficients] in
private theorem rem_mod_factor_right {M H z : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rem (rem z (M * H)) H ≐ rem z H :=
  (congrAp2 remF (congrAp2 remF (.eqRefl z) (mul_comm M H)) (.eqRefl H)).eqTrans
    (rem_mod_factor_left hH hM)

omit [Coefficients] in
private theorem crt_unique_coprime {M H x y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] prime H)
    (hndHM : Γ ⊢[PRAAx] neg (dvd H M))
    (hxM : Γ ⊢[PRAAx] rem x M ≐ rem y M) (hxH : Γ ⊢[PRAAx] rem x H ≐ rem y H) :
    Γ ⊢[PRAAx] rem x (M * H) ≐ rem y (M * H) := by
  have hH_pos := Common.pos_of_one_le (le_trans Common.one_le_two hH.andE₁)
  have hM_pos := Common.pos_of_one_le hM
  have hgcd : Γ ⊢[PRAAx] gcd H M ≐ one := gcd_prime hH hndHM
  have hu := crt_unique_at hH_pos hM_pos hxH hxM
  have hquo1 : Γ ⊢[PRAAx] quo M one ≐ M :=
    (div_mod_unique_at (.eqRefl one) (by ipra_ring : Γ ⊢[PRAAx] M ≐ one * M + zero)
      (le_refl one)).andE₁
  have hmod_eq : Γ ⊢[PRAAx] H * quo M (gcd H M) ≐ M * H :=
    (congrMul (.eqRefl H) ((congrAp2 quoF (.eqRefl M) hgcd).eqTrans hquo1)).eqTrans (mul_comm H M)
  exact (congrAp2 remF (.eqRefl x) hmod_eq.eqSymm).eqTrans
    (hu.eqTrans (congrAp2 remF (.eqRefl y) hmod_eq))

omit [Coefficients] in
private theorem rem_one_zero (a : PTm n) : Γ ⊢[PRAAx] rem a one ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt (rem a one) one := (div_mod_at (x := a) (.eqRefl one)).andE₂
  exact le_antisymm (Order.le_of_lt_succ hlt) (zero_le _)

private def crtLiftIdx (ceM eH MH x : PTm n) : PTm n :=
  rem (ceM + eH * x) MH
omit [Coefficients] in
ipra_subst crtLiftIdx [subst_ap2, PTm.subst_add, PTm.subst_mul]

private def crtUnitSeq (L_seq ceM eH MH H : PTm n) : PTm n :=
  sequence (entry (fstT (fstT (var 1)))
      (crtLiftIdx (sndT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)))
    H (pairT (pairT L_seq ceM) (pairT eH MH))
omit [Coefficients] in
ipra_subst crtUnitSeq [subst_sequence, subst_pairT]

omit [Coefficients] in
private theorem crt_unit_seq_at (L_seq ceM eH MH H x : PTm n) (hx : Γ ⊢[PRAAx] lt x H) :
    Γ ⊢[PRAAx] entry (crtUnitSeq L_seq ceM eH MH H) x ≐
      entry L_seq (crtLiftIdx ceM eH MH x) := by
  refine (sequence_decode _ hx).eqTrans ?_
  simp only [inst2, subst_entry, subst_crtLiftIdx, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hL : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT L_seq ceM) (pairT eH MH))) ≐ L_seq :=
    (congrFst (fst_pair _ _)).eqTrans (fst_pair L_seq ceM)
  have hce : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT L_seq ceM) (pairT eH MH))) ≐ ceM :=
    (congrSnd (fst_pair _ _)).eqTrans (snd_pair L_seq ceM)
  have heH : Γ ⊢[PRAAx] fstT (sndT (pairT (pairT L_seq ceM) (pairT eH MH))) ≐ eH :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair eH MH)
  have hMH : Γ ⊢[PRAAx] sndT (sndT (pairT (pairT L_seq ceM) (pairT eH MH))) ≐ MH :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair eH MH)
  exact entry_congr hL (congrAp2 remF (congrAdd hce (congrMul heH (.eqRefl x))) hMH)

omit [Coefficients] in
private theorem crt_lift_unit_props {u₀ c eM eH M H x : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] prime H)
    (hu₀1 : Γ ⊢[PRAAx] le one u₀) (hu₀g : Γ ⊢[PRAAx] gcd u₀ (M * H) ≐ one)
    (hc : Γ ⊢[PRAAx] rem c M ≐ rem u₀ M)
    (heM_H : Γ ⊢[PRAAx] rem eM H ≐ zero) (heM_M : Γ ⊢[PRAAx] rem eM M ≐ rem one M)
    (heH_H : Γ ⊢[PRAAx] rem eH H ≐ one) (heH_M : Γ ⊢[PRAAx] rem eH M ≐ zero)
    (hx1 : Γ ⊢[PRAAx] le one x) (hxH : Γ ⊢[PRAAx] lt x H) :
    let u := crtLiftIdx (c * eM) eH (M * H) x
    (Γ ⊢[PRAAx] le one u) ∧ (Γ ⊢[PRAAx] lt u (M * H)) ∧ (Γ ⊢[PRAAx] gcd u (M * H) ≐ one) ∧
    (Γ ⊢[PRAAx] rem u M ≐ rem c M) ∧ (Γ ⊢[PRAAx] rem u H ≐ x) := by
  intro u
  have hH2 := hH.andE₁
  have hH1 := le_trans Common.one_le_two hH2
  have hM_pos := Common.pos_of_one_le hM
  have hH_pos := Common.pos_of_one_le hH1
  have hMH_pos := Common.pos_of_one_le (mul_ge_one hM hH1)
  have hu_lt : Γ ⊢[PRAAx] lt u (M * H) := (div_mod_at (x := c * eM + eH * x) hMH_pos).andE₂
  have hu_rem_H : Γ ⊢[PRAAx] rem u H ≐ x := by
    have h1 := rem_mod_factor_right (z := c * eM + eH * x) hM hH1
    have hce0 : Γ ⊢[PRAAx] rem (c * eM) H ≐ rem zero H :=
      (rem_mul_congr_both hH_pos (.eqRefl (rem c H)) (heM_H.eqTrans (rem_zero H).eqSymm)).eqTrans
        (congrAp2 remF (mul_zero c) (.eqRefl H))
    have heHx : Γ ⊢[PRAAx] rem (eH * x) H ≐ rem x H :=
      (rem_mul_congr_both hH_pos (heH_H.eqTrans (Division.div_mod_of_lt hH_pos hH2).andE₂.eqSymm)
        (.eqRefl (rem x H))).eqTrans (congrAp2 remF (one_mul x) (.eqRefl H))
    exact h1.eqTrans ((rem_add_congr hH_pos hce0 heHx).eqTrans
      ((congrAp2 remF (zero_add x) (.eqRefl H)).eqTrans (Division.div_mod_of_lt hH_pos hxH).andE₂))
  have hu1 : Γ ⊢[PRAAx] le one u := by
    refine .orE (zero_or_succ u) ?_ ?_
    · have hx0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero :=
        hu_rem_H.wk.eqSymm.eqTrans ((congrAp2 remF Prf.hyp0 (.eqRefl H)).eqTrans (rem_zero H))
      exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hx1.wk).eqSymm.eqTrans hx0))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
  have hu_ndH : Γ ⊢[PRAAx] neg (dvd H u) := by
    refine .impI ?_
    have hx0 : (dvd H u :: Γ) ⊢[PRAAx] x ≐ zero := hu_rem_H.wk.eqSymm.eqTrans Prf.hyp0
    exact succ_ne_zero ((Common.pos_of_one_le hx1.wk).eqSymm.eqTrans hx0)
  have hu_rem_M : Γ ⊢[PRAAx] rem u M ≐ rem c M := by
    have h1 := rem_mod_factor_left (z := c * eM + eH * x) hM hH1
    have hce : Γ ⊢[PRAAx] rem (c * eM) M ≐ rem c M :=
      (rem_mul_congr_both hM_pos (.eqRefl (rem c M)) heM_M).eqTrans
        (congrAp2 remF (Common.mul_one_right c) (.eqRefl M))
    have heHx : Γ ⊢[PRAAx] rem (eH * x) M ≐ rem zero M :=
      (rem_mul_congr_both hM_pos (heH_M.eqTrans (rem_zero M).eqSymm) (.eqRefl (rem x M))).eqTrans
        (congrAp2 remF (zero_mul x) (.eqRefl M))
    exact h1.eqTrans ((rem_add_congr hM_pos hce heHx).eqTrans
      (congrAp2 remF (add_zero c) (.eqRefl M)))
  have hgcd_u₀M := coprime_of_coprime_mul_left hu₀1 hu₀g
  have hgcd_uM := coprime_of_rem_eq hu1 hM (hu_rem_M.eqTrans hc) hgcd_u₀M
  have hgcd_uH := coprime_prime_right hu1 hH hu_ndH
  exact ⟨hu1, hu_lt, coprime_mul_right hu1 hgcd_uM hgcd_uH, hu_rem_M, hu_rem_H⟩

/-- Coprime composite-modulus (`H_c = M * H`, `1 ≤ M`, prime `H`, `H ∤ M`) first-visible-coefficient
obstruction **restricted strictly to true unit labels** (`gcd u (M * H) ≐ one`,
`gcd v (M * H) ≐ one`): if any pair of unit labels `u₀, v₀` of `M * H` in the same residue class
modulo `M` (`rem u₀ M ≐ rem v₀ M` — automatic for all unit pairs whenever `M ≤ 2`) produces a
nonzero coordinate `k₀ < I` modulo `p`, then `r0UnitSingleFormEq` is impossible. -/
theorem composite_unit_label_first_visible_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z M H A₀ I S₁ y a L_seq u₀ v₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hM : Γ ⊢[PRAAx] le one M) (ndHM : Γ ⊢[PRAAx] neg (dvd H M))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G)) (hI : Γ ⊢[PRAAx] le two I)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z (M * H))
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y)
    (hu₀1 : Γ ⊢[PRAAx] le one u₀) (hu₀g : Γ ⊢[PRAAx] gcd u₀ (M * H) ≐ one)
    (huvM : Γ ⊢[PRAAx] rem u₀ M ≐ rem v₀ M)
    (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
      (coeffPower p G R S Z (rem (p * u₀ + v₀) (M * H)))) y) k₀))) :
    Γ ⊢[PRAAx] neg (r0UnitSingleFormEq φ p G R S Z (M * H) A₀ I S₁ y a L_seq) := by
  refine .impI ?_
  let Γ0 := r0UnitSingleFormEq φ p G R S Z (M * H) A₀ I S₁ y a L_seq :: Γ
  have hp_0 : Γ0 ⊢[PRAAx] prime p := hp.wk
  have hH_0 : Γ0 ⊢[PRAAx] prime H := hH.wk
  have ndpH_0 : Γ0 ⊢[PRAAx] neg (dvd p H) := ndpH.wk
  have ndHp_0 : Γ0 ⊢[PRAAx] neg (dvd H (pred p)) := ndHp.wk
  have hM_0 : Γ0 ⊢[PRAAx] le one M := hM.wk
  have ndHM_0 : Γ0 ⊢[PRAAx] neg (dvd H M) := ndHM.wk
  have hG_0 : Γ0 ⊢[PRAAx] le one G := hG.wk
  have hR_0 : Γ0 ⊢[PRAAx] lt R (pw p G) := hR.wk
  have hI_0 : Γ0 ⊢[PRAAx] le two I := hI.wk
  have hsep_0 : Γ0 ⊢[PRAAx] separatedPowers p G R S Z (M * H) := hsep.wk
  have hlin_0 : Γ0 ⊢[PRAAx] linearVecMapModP φ p G I y := hlin.wk
  have hu₀1_0 : Γ0 ⊢[PRAAx] le one u₀ := hu₀1.wk
  have hu₀g_0 : Γ0 ⊢[PRAAx] gcd u₀ (M * H) ≐ one := hu₀g.wk
  have huvM_0 : Γ0 ⊢[PRAAx] rem u₀ M ≐ rem v₀ M := huvM.wk
  have hk₀_0 : Γ0 ⊢[PRAAx] lt k₀ I := hk₀.wk
  have hnz_0 : Γ0 ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
    (coeffPower p G R S Z (rem (p * u₀ + v₀) (M * H)))) y) k₀)) := hnz.wk
  have hH_pos0 := Common.pos_of_one_le (le_trans Common.one_le_two hH_0.andE₁)
  have hM_pos0 := Common.pos_of_one_le hM_0
  have hgcdHM0 : Γ0 ⊢[PRAAx] gcd H M ≐ one := gcd_prime hH_0 ndHM_0
  have hc_eM : Γ0 ⊢[PRAAx] rem zero (gcd H M) ≐ rem one (gcd H M) :=
    (congrAp2 remF (.eqRefl zero) hgcdHM0).eqTrans
      ((rem_one_zero zero).eqTrans ((rem_one_zero one).eqSymm.eqTrans
        (congrAp2 remF (.eqRefl one) hgcdHM0.eqSymm)))
  have hex_eM := crt_exists_at (A := H) (B := M) (r := zero) (s := one) hH_pos0 hM_pos0 hc_eM
  refine Prf.exE hex_eM ?_
  let fm_eM : Fm PTm (n + 1) :=
    rem (var 0) (Syn.shift H) ≐ rem (Syn.shift (zero : PTm n)) (Syn.shift H) ⋏
    rem (var 0) (Syn.shift M) ≐ rem (Syn.shift (one : PTm n)) (Syn.shift M)
  let Γ1 : List (Fm PTm (n + 1)) := fm_eM :: Γ0.map Fm.shift
  have hH_1 : Γ1 ⊢[PRAAx] prime (Syn.shift H) := (shift_prime H ▸ hH_0.shift).wk
  have hH_pos1 := Common.pos_of_one_le (le_trans Common.one_le_two hH_1.andE₁)
  have hM_1 : Γ1 ⊢[PRAAx] le one (Syn.shift M) := (shift_le_one hM_0).wk
  have hM_pos1 := Common.pos_of_one_le hM_1
  have hgcdHM1 : Γ1 ⊢[PRAAx] gcd (Syn.shift H) (Syn.shift M) ≐ one :=
    gcd_prime hH_1
      (by
        have hs := ndHM_0.shift
        simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
          PTm.subst_zero] at hs
        exact hs.wk)
  have hc_eH : Γ1 ⊢[PRAAx] rem one (gcd (Syn.shift H) (Syn.shift M)) ≐
      rem zero (gcd (Syn.shift H) (Syn.shift M)) :=
    (congrAp2 remF (.eqRefl one) hgcdHM1).eqTrans
      ((rem_one_zero one).eqTrans ((rem_one_zero zero).eqSymm.eqTrans
        (congrAp2 remF (.eqRefl zero) hgcdHM1.eqSymm)))
  have hex_eH := crt_exists_at (A := Syn.shift H) (B := Syn.shift M) (r := one) (s := zero)
    hH_pos1 hM_pos1 hc_eH
  refine Prf.exE hex_eH ?_
  let fm_eH : Fm PTm (n + 1 + 1) :=
    rem (var 0) (Syn.shift (Syn.shift H)) ≐ rem (Syn.shift (one : PTm (n + 1))) (Syn.shift (Syn.shift H)) ⋏
    rem (var 0) (Syn.shift (Syn.shift M)) ≐ rem (Syn.shift (zero : PTm (n + 1))) (Syn.shift (Syn.shift M))
  let sh2 : PTm n → PTm (n + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Γ2 : List (Fm PTm (n + 1 + 1)) := fm_eH :: Γ1.map Fm.shift
  let wk2 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Γ2 ⊢[PRAAx] ψ.shift.shift) :=
    fun h => h.shift.wk.shift.wk
  let eM : PTm (n + 1 + 1) := var 1
  let eH : PTm (n + 1 + 1) := var 0
  have hp_2 : Γ2 ⊢[PRAAx] prime (sh2 p) := by
    have hs := wk2 hp_0; rwa [shift_prime, shift_prime] at hs
  have hH_2 : Γ2 ⊢[PRAAx] prime (sh2 H) := by
    have hs := wk2 hH_0; rwa [shift_prime, shift_prime] at hs
  have hp2_2 := hp_2.andE₁
  have hH2_2 := hH_2.andE₁
  have hH1_2 := le_trans Common.one_le_two hH2_2
  have hH_pos2 := Common.pos_of_one_le hH1_2
  have ndpH_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (sh2 H)) := by
    have hs := wk2 ndpH_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have ndHp_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) (pred (sh2 p))) := by
    have hs := wk2 ndHp_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_pred, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hM_2 : Γ2 ⊢[PRAAx] le one (sh2 M) := (shift_le_one (shift_le_one hM_0).wk).wk
  have hM_pos2 := Common.pos_of_one_le hM_2
  have ndHM_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) (sh2 M)) := by
    have hs := wk2 ndHM_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hG_2 : Γ2 ⊢[PRAAx] le one (sh2 G) := (shift_le_one (shift_le_one hG_0).wk).wk
  have hR_2 : Γ2 ⊢[PRAAx] lt (sh2 R) (pw (sh2 p) (sh2 G)) := by
    have hs := wk2 hR_0; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hI_2 : Γ2 ⊢[PRAAx] le two (sh2 I) := (shift_le_two (shift_le_two hI_0).wk).wk
  have hsep_2 : Γ2 ⊢[PRAAx] separatedPowers (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 M * sh2 H) := by
    have hs := wk2 hsep_0
    have h_sp := hs; simp only [sh2, Fm.shift, subst_separatedPowers, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have hlin_2 : Γ2 ⊢[PRAAx] linearVecMapModP φ (sh2 p) (sh2 G) (sh2 I) (sh2 y) := by
    have hs := wk2 hlin_0
    have h_sp := hs; simp only [sh2, Fm.shift, subst_linearVecMapModP] at h_sp ⊢; exact h_sp
  have hu₀1_2 : Γ2 ⊢[PRAAx] le one (sh2 u₀) := (shift_le_one (shift_le_one hu₀1_0).wk).wk
  have hu₀g_2 : Γ2 ⊢[PRAAx] gcd (sh2 u₀) (sh2 M * sh2 H) ≐ one := by
    have hs := wk2 hu₀g_0
    have h_sp := hs; simp only [sh2, Fm.shift, Fm.subst_eq, subst_gcd, PTm.subst_mul, one,
      PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have huvM_2 : Γ2 ⊢[PRAAx] rem (sh2 u₀) (sh2 M) ≐ rem (sh2 v₀) (sh2 M) := by
    have hs := wk2 huvM_0
    have h_sp := hs; simp only [sh2, Fm.shift, Fm.subst_eq, subst_ap2] at h_sp ⊢; exact h_sp
  have hk₀_2 : Γ2 ⊢[PRAAx] lt (sh2 k₀) (sh2 I) := by
    have hs := wk2 hk₀_0; rwa [shift_lt_fm, shift_lt_fm] at hs
  have hnz_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S)
      (sh2 A₀) (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
        (rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 M * sh2 H)))) (sh2 y)) (sh2 k₀))) := by
    have hs := wk2 hnz_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      subst_entry, subst_inst2, subst_coeffMul, subst_coeffPower, PTm.subst_add, PTm.subst_mul,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heq_2 : Γ2 ⊢[PRAAx] r0UnitSingleFormEq φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 M * sh2 H) (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) := by
    have hs := wk2 (Prf.hyp0 : Γ0 ⊢[PRAAx] _)
    have h_sp := hs; simp only [sh2, Fm.shift, subst_r0UnitSingleFormEq, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heM_raw : Γ2 ⊢[PRAAx] fm_eM.shift := (Prf.hyp0 : Γ1 ⊢[PRAAx] fm_eM).shift.wk
  have heM_H : Γ2 ⊢[PRAAx] rem eM (sh2 H) ≐ zero := by
    have h1 := heM_raw.andE₁
    simp only [Syn.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero, Syn.subst_var] at h1
    exact h1.eqTrans (rem_zero (sh2 H))
  have heM_M : Γ2 ⊢[PRAAx] rem eM (sh2 M) ≐ rem one (sh2 M) := by
    have h1 := heM_raw.andE₂
    simp only [Syn.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var] at h1
    exact h1
  have heH_raw : Γ2 ⊢[PRAAx] fm_eH := Prf.hyp0
  have heH_H : Γ2 ⊢[PRAAx] rem eH (sh2 H) ≐ one := by
    have h1 := heH_raw.andE₁
    simp only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero] at h1
    exact h1.eqTrans (Division.div_mod_of_lt hH_pos2 hH2_2).andE₂
  have heH_M : Γ2 ⊢[PRAAx] rem eH (sh2 M) ≐ zero := by
    have h1 := heH_raw.andE₂
    simp only [Syn.shift, PTm.subst_zero] at h1
    exact h1.eqTrans (rem_zero (sh2 M))
  have heH_ndH : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) eH) :=
    .impI (succ_ne_zero (heH_H.wk.eqSymm.eqTrans Prf.hyp0))
  let ZH := coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) eH
  have hsep_ZH : Γ2 ⊢[PRAAx] separatedPowers (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH (sh2 H) :=
    separated_powers_of_crt_exponent (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 M) (sh2 H) eH
      hp2_2 hG_2 hR_2 hM_2 hH_2 heH_M heH_ndH hsep_2
  let c := rem (sh2 u₀) (sh2 M)
  let shiftExp := (sh2 p + one) * (c * eM)
  let A₀' := coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
    (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) shiftExp)
  let r₀ := rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 H)
  have hr₀_lt : Γ2 ⊢[PRAAx] lt r₀ (sh2 H) := (div_mod_at hH_pos2).andE₂
  have hrem_r₀_MH : Γ2 ⊢[PRAAx] rem (shiftExp + eH * r₀) (sh2 M * sh2 H) ≐
      rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 M * sh2 H) := by
    refine crt_unique_coprime hM_2 hH_2 ndHM_2 ?_ ?_
    · have hceM : Γ2 ⊢[PRAAx] rem (c * eM) (sh2 M) ≐ rem (sh2 u₀) (sh2 M) :=
        (rem_mul_congr_both hM_pos2 (rem_idem hM_2) heM_M).eqTrans
          (congrAp2 remF (Common.mul_one_right (sh2 u₀)) (.eqRefl (sh2 M)))
      have hshM : Γ2 ⊢[PRAAx] rem shiftExp (sh2 M) ≐ rem ((sh2 p + one) * sh2 u₀) (sh2 M) :=
        rem_mul_congr_both hM_pos2 (.eqRefl _) hceM
      have heHr : Γ2 ⊢[PRAAx] rem (eH * r₀) (sh2 M) ≐ rem zero (sh2 M) :=
        (rem_mul_congr_both hM_pos2 (heH_M.eqTrans (rem_zero (sh2 M)).eqSymm) (.eqRefl _)).eqTrans
          (congrAp2 remF (zero_mul r₀) (.eqRefl (sh2 M)))
      have hL : Γ2 ⊢[PRAAx] rem (shiftExp + eH * r₀) (sh2 M) ≐ rem ((sh2 p + one) * sh2 u₀) (sh2 M) :=
        (rem_add_congr hM_pos2 hshM heHr).eqTrans
          (congrAp2 remF (add_zero _) (.eqRefl (sh2 M)))
      have hR : Γ2 ⊢[PRAAx] rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 M) ≐
          rem ((sh2 p + one) * sh2 u₀) (sh2 M) :=
        (rem_add_congr hM_pos2 (.eqRefl _) huvM_2.eqSymm).eqTrans
          (congrAp2 remF (by ipra_ring : Γ2 ⊢[PRAAx] sh2 p * sh2 u₀ + sh2 u₀ ≐
            (sh2 p + one) * sh2 u₀) (.eqRefl (sh2 M)))
      exact hL.eqTrans hR.eqSymm
    · have hceH : Γ2 ⊢[PRAAx] rem (c * eM) (sh2 H) ≐ rem zero (sh2 H) :=
        (rem_mul_congr_both hH_pos2 (.eqRefl _) (heM_H.eqTrans (rem_zero (sh2 H)).eqSymm)).eqTrans
          (congrAp2 remF (mul_zero c) (.eqRefl (sh2 H)))
      have hshH : Γ2 ⊢[PRAAx] rem shiftExp (sh2 H) ≐ rem zero (sh2 H) :=
        (rem_mul_congr_both hH_pos2 (.eqRefl _) hceH).eqTrans
          (congrAp2 remF (mul_zero _) (.eqRefl (sh2 H)))
      have heHr : Γ2 ⊢[PRAAx] rem (eH * r₀) (sh2 H) ≐ rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 H) :=
        (rem_mul_congr_both hH_pos2
          (heH_H.eqTrans (Division.div_mod_of_lt hH_pos2 hH2_2).andE₂.eqSymm)
          (rem_idem hH1_2)).eqTrans
          (congrAp2 remF (one_mul _) (.eqRefl (sh2 H)))
      exact (rem_add_congr hH_pos2 hshH heHr).eqTrans
        (congrAp2 remF (zero_add _) (.eqRefl (sh2 H)))
  have hA₀'_r₀ : Γ2 ⊢[PRAAx] coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) A₀'
      (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH r₀) ≐
      coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
          (rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 M * sh2 H))) := by
    have hpow1 : Γ2 ⊢[PRAAx] coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) shiftExp)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH r₀) ≐
        coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
          (rem (sh2 p * sh2 u₀ + sh2 v₀) (sh2 M * sh2 H)) :=
      (mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl _)
        (coeff_power_mul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) eH r₀ hp2_2 hG_2 hR_2).eqSymm).eqTrans
        ((coeff_power_add (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) shiftExp (eH * r₀)
          hp2_2 hG_2 hR_2).eqSymm.eqTrans
          ((root_power_rem (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 M * sh2 H) _
            hsep_2.andE₁).eqTrans
            (coeff_power_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 Z)) hrem_r₀_MH)))
    exact (coeff_mul_assoc (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀) _ _ hp2_2 hG_2 hR_2).eqTrans
      (mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 A₀)) hpow1)
  have hnz_A₀' : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G)
      (sh2 R) (sh2 S) A₀' (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH r₀)) (sh2 y)) (sh2 k₀))) := by
    refine .impI ?_
    have he := congrAp2 remF (entry_congr (congrInst2 φ hA₀'_r₀ (.eqRefl (sh2 y)))
      (.eqRefl (sh2 k₀))) (.eqRefl (sh2 p))
    exact hnz_2.wk.impE (he.wk.eqSymm.eqTrans Prf.hyp0)
  let L_unit := crtUnitSeq (sh2 L_seq) (c * eM) eH (sh2 M * sh2 H) (sh2 H)
  have hnot := first_visible_coefficient_obstruction φ (sh2 p) (sh2 G) (sh2 R) (sh2 S)
    ZH (sh2 H) A₀' (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) L_unit r₀ (sh2 k₀)
    hp_2 hH_2 ndpH_2 ndHp_2 hG_2 hR_2 hI_2 hsep_ZH hlin_2 hr₀_lt hk₀_2 hnz_A₀'
  refine hnot.impE (.allI (.impI (.impI ?_)))
  let Γ3 : List (Fm PTm (n + 1 + 1 + 1)) :=
    lt (var 0) (Syn.shift (sh2 H)) :: le one (var 0) :: Γ2.map Fm.shift
  refine .allI (.impI (.impI ?_))
  let sh4 : PTm (n + 1 + 1) → PTm (n + 1 + 1 + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Γ4 : List (Fm PTm (n + 1 + 1 + 1 + 1)) :=
    lt (var 0) (sh4 (sh2 H)) :: le one (var 0) :: Γ3.map Fm.shift
  let wk4 : ∀ {ψ : Fm PTm (n + 1 + 1)}, (Γ2 ⊢[PRAAx] ψ) → (Γ4 ⊢[PRAAx] ψ.shift.shift) :=
    fun {ψ} h => ((h.shift.wk.wk : Γ3 ⊢[PRAAx] ψ.shift).shift.wk.wk)
  let x : PTm (n + 1 + 1 + 1 + 1) := var 1
  let v : PTm (n + 1 + 1 + 1 + 1) := var 0
  have hx1 : Γ4 ⊢[PRAAx] le one x := by
    have hs := (Prf.hyp1 : Γ3 ⊢[PRAAx] le one (var 0)).shift
    simp only [Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var] at hs
    exact hs.wk.wk
  have hxH : Γ4 ⊢[PRAAx] lt x (sh4 (sh2 H)) := by
    have hs := (Prf.hyp0 : Γ3 ⊢[PRAAx] lt (var 0) (Syn.shift (sh2 H))).shift
    simp only [Fm.shift, subst_lt, Syn.subst_var] at hs
    exact hs.wk.wk
  have hv1 : Γ4 ⊢[PRAAx] le one v := Prf.hyp1
  have hvH : Γ4 ⊢[PRAAx] lt v (sh4 (sh2 H)) := Prf.hyp0
  let p4 := sh4 (sh2 p); let G4 := sh4 (sh2 G); let R4 := sh4 (sh2 R); let S4 := sh4 (sh2 S)
  let Z4 := sh4 (sh2 Z); let M4 := sh4 (sh2 M); let H4 := sh4 (sh2 H); let A₀4 := sh4 (sh2 A₀)
  let I4 := sh4 (sh2 I); let S₁4 := sh4 (sh2 S₁); let y4 := sh4 (sh2 y); let a4 := sh4 (sh2 a)
  let L4 := sh4 (sh2 L_seq); let u₀4 := sh4 (sh2 u₀)
  let eM4 := sh4 eM; let eH4 := sh4 eH; let c4 := rem u₀4 M4
  have hp2_4 : Γ4 ⊢[PRAAx] le two p4 := (shift_le_two (shift_le_two hp2_2).wk.wk).wk.wk
  have hH_4 : Γ4 ⊢[PRAAx] prime H4 := by
    have hs := wk4 hH_2; rwa [shift_prime, shift_prime] at hs
  have hH2_4 := hH_4.andE₁
  have hH1_4 := le_trans Common.one_le_two hH2_4
  have hH_pos4 := Common.pos_of_one_le hH1_4
  have hM_4 : Γ4 ⊢[PRAAx] le one M4 := (shift_le_one (shift_le_one hM_2).wk.wk).wk.wk
  have hM_pos4 := Common.pos_of_one_le hM_4
  have ndHM_4 : Γ4 ⊢[PRAAx] neg (dvd H4 M4) := by
    have hs := wk4 ndHM_2
    have h_sp := hs; simp only [H4, M4, sh4, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
      subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hG_4 : Γ4 ⊢[PRAAx] le one G4 := (shift_le_one (shift_le_one hG_2).wk.wk).wk.wk
  have hR_4 : Γ4 ⊢[PRAAx] lt R4 (pw p4 G4) := by
    have hs := wk4 hR_2; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hu₀1_4 : Γ4 ⊢[PRAAx] le one u₀4 := (shift_le_one (shift_le_one hu₀1_2).wk.wk).wk.wk
  have hu₀g_4 : Γ4 ⊢[PRAAx] gcd u₀4 (M4 * H4) ≐ one := by
    have hs := wk4 hu₀g_2
    have h_sp := hs; simp only [u₀4, M4, H4, sh4, Fm.shift, Fm.subst_eq, subst_gcd, PTm.subst_mul, one,
      PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hsep_4 : Γ4 ⊢[PRAAx] separatedPowers p4 G4 R4 S4 Z4 (M4 * H4) := by
    have hs := wk4 hsep_2
    have h_sp := hs; simp only [p4, G4, R4, S4, Z4, M4, H4, sh4, Fm.shift, subst_separatedPowers,
      PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heq_4 : Γ4 ⊢[PRAAx] r0UnitSingleFormEq φ p4 G4 R4 S4 Z4 (M4 * H4) A₀4 I4 S₁4 y4 a4 L4 := by
    have hs := wk4 heq_2
    have h_sp := hs; simp only [p4, G4, R4, S4, Z4, M4, H4, A₀4, I4, S₁4, y4, a4, L4, sh4, Fm.shift,
      subst_r0UnitSingleFormEq, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heM_H4 : Γ4 ⊢[PRAAx] rem eM4 H4 ≐ zero := by
    have hs := wk4 heM_H; have h_sp := hs; simp only [eM4, H4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heM_M4 : Γ4 ⊢[PRAAx] rem eM4 M4 ≐ rem one M4 := by
    have hs := wk4 heM_M
    have h_sp := hs; simp only [eM4, M4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heH_H4 : Γ4 ⊢[PRAAx] rem eH4 H4 ≐ one := by
    have hs := wk4 heH_H
    have h_sp := hs; simp only [eH4, H4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heH_M4 : Γ4 ⊢[PRAAx] rem eH4 M4 ≐ zero := by
    have hs := wk4 heH_M; have h_sp := hs; simp only [eH4, M4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hc_rem : Γ4 ⊢[PRAAx] rem c4 M4 ≐ rem u₀4 M4 := rem_idem hM_4
  have hpx := crt_lift_unit_props hM_4 hH_4 hu₀1_4 hu₀g_4 hc_rem heM_H4 heM_M4 heH_H4 heH_M4 hx1 hxH
  have hpv := crt_lift_unit_props hM_4 hH_4 hu₀1_4 hu₀g_4 hc_rem heM_H4 heM_M4 heH_H4 heH_M4 hv1 hvH
  let ux := crtLiftIdx (c4 * eM4) eH4 (M4 * H4) x
  let uv := crtLiftIdx (c4 * eM4) eH4 (M4 * H4) v
  have hinst := r0_unit_single_form_at φ p4 G4 R4 S4 Z4 (M4 * H4) A₀4 I4 S₁4 y4 a4 L4 ux uv heq_4
    hpx.1 hpx.2.1 hpx.2.2.1 hpv.1 hpv.2.1 hpv.2.2.1
  let shiftExp4 := (p4 + one) * (c4 * eM4)
  let r4 := rem (p4 * x + v) H4
  have hrem_xv : Γ4 ⊢[PRAAx] rem (shiftExp4 + eH4 * r4) (M4 * H4) ≐ rem (p4 * ux + uv) (M4 * H4) := by
    refine crt_unique_coprime hM_4 hH_4 ndHM_4 ?_ ?_
    · have hceM : Γ4 ⊢[PRAAx] rem (c4 * eM4) M4 ≐ rem c4 M4 :=
        (rem_mul_congr_both hM_pos4 (.eqRefl _) heM_M4).eqTrans
          (congrAp2 remF (Common.mul_one_right c4) (.eqRefl M4))
      have hshM : Γ4 ⊢[PRAAx] rem shiftExp4 M4 ≐ rem ((p4 + one) * c4) M4 :=
        rem_mul_congr_both hM_pos4 (.eqRefl _) hceM
      have heHr : Γ4 ⊢[PRAAx] rem (eH4 * r4) M4 ≐ rem zero M4 :=
        (rem_mul_congr_both hM_pos4 (heH_M4.eqTrans (rem_zero M4).eqSymm) (.eqRefl _)).eqTrans
          (congrAp2 remF (zero_mul r4) (.eqRefl M4))
      have hL := (rem_add_congr hM_pos4 hshM heHr).eqTrans (congrAp2 remF (add_zero _) (.eqRefl M4))
      have hR : Γ4 ⊢[PRAAx] rem (p4 * ux + uv) M4 ≐ rem ((p4 + one) * c4) M4 :=
        (rem_add_congr hM_pos4 (rem_mul_congr_both hM_pos4 (.eqRefl _) hpx.2.2.2.1) hpv.2.2.2.1).eqTrans
          (congrAp2 remF (by ipra_ring : Γ4 ⊢[PRAAx] p4 * c4 + c4 ≐ (p4 + one) * c4) (.eqRefl M4))
      exact hL.eqTrans hR.eqSymm
    · have hceH : Γ4 ⊢[PRAAx] rem (c4 * eM4) H4 ≐ rem zero H4 :=
        (rem_mul_congr_both hH_pos4 (.eqRefl _) (heM_H4.eqTrans (rem_zero H4).eqSymm)).eqTrans
          (congrAp2 remF (mul_zero c4) (.eqRefl H4))
      have hshH : Γ4 ⊢[PRAAx] rem shiftExp4 H4 ≐ rem zero H4 :=
        (rem_mul_congr_both hH_pos4 (.eqRefl _) hceH).eqTrans
          (congrAp2 remF (mul_zero _) (.eqRefl H4))
      have heHr : Γ4 ⊢[PRAAx] rem (eH4 * r4) H4 ≐ rem (p4 * x + v) H4 :=
        (rem_mul_congr_both hH_pos4
          (heH_H4.eqTrans (Division.div_mod_of_lt hH_pos4 hH2_4).andE₂.eqSymm)
          (rem_idem hH1_4)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl H4))
      have hL := (rem_add_congr hH_pos4 hshH heHr).eqTrans (congrAp2 remF (zero_add _) (.eqRefl H4))
      have hpx_rem : Γ4 ⊢[PRAAx] rem ux H4 ≐ rem x H4 :=
        hpx.2.2.2.2.eqTrans (Division.div_mod_of_lt hH_pos4 hxH).andE₂.eqSymm
      have hpv_rem : Γ4 ⊢[PRAAx] rem uv H4 ≐ rem v H4 :=
        hpv.2.2.2.2.eqTrans (Division.div_mod_of_lt hH_pos4 hvH).andE₂.eqSymm
      have hR : Γ4 ⊢[PRAAx] rem (p4 * ux + uv) H4 ≐ rem (p4 * x + v) H4 :=
        rem_add_congr hH_pos4 (rem_mul_congr_both hH_pos4 (.eqRefl _) hpx_rem) hpv_rem
      exact hL.eqTrans hR.eqSymm
  have hRHS_eq : Γ4 ⊢[PRAAx] coeffMul p4 G4 R4 S4
      (coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 shiftExp4))
      (coeffPower p4 G4 R4 S4 (coeffPower p4 G4 R4 S4 Z4 eH4) r4) ≐
      coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 (rem (p4 * ux + uv) (M4 * H4))) :=
    (coeff_mul_assoc p4 G4 R4 S4 A₀4 _ _ hp2_4 hG_4 hR_4).eqTrans
      (mul_pair_congr p4 G4 R4 S4 (.eqRefl A₀4)
        ((mul_pair_congr p4 G4 R4 S4 (.eqRefl _)
          (coeff_power_mul p4 G4 R4 S4 Z4 eH4 r4 hp2_4 hG_4 hR_4).eqSymm).eqTrans
          ((coeff_power_add p4 G4 R4 S4 Z4 shiftExp4 (eH4 * r4) hp2_4 hG_4 hR_4).eqSymm.eqTrans
            ((root_power_rem p4 G4 R4 S4 Z4 (M4 * H4) _ hsep_4.andE₁).eqTrans
              (coeff_power_congr p4 G4 R4 S4 (.eqRefl Z4) hrem_xv)))))
  have hLx := crt_unit_seq_at L4 (c4 * eM4) eH4 (M4 * H4) H4 x hxH
  have hLv := crt_unit_seq_at L4 (c4 * eM4) eH4 (M4 * H4) H4 v hvH
  have hL_eq : Γ4 ⊢[PRAAx] coeffScale p4 I4 one (coeffMul p4 I4 zero S₁4 a4
      (coeffMul p4 I4 zero S₁4
        (coeffPower p4 I4 zero S₁4 (entry (crtUnitSeq L4 (c4 * eM4) eH4 (M4 * H4) H4) x) p4)
        (entry (crtUnitSeq L4 (c4 * eM4) eH4 (M4 * H4) H4) v))) ≐
      coeffScale p4 I4 one (coeffMul p4 I4 zero S₁4 a4
        (coeffMul p4 I4 zero S₁4 (coeffPower p4 I4 zero S₁4 (entry L4 ux) p4) (entry L4 uv))) :=
    scalar_right_congr p4 I4 one (mul_pair_congr p4 I4 zero S₁4 (.eqRefl a4)
      (mul_pair_congr p4 I4 zero S₁4 (coeff_power_congr p4 I4 zero S₁4 hLx (.eqRefl p4)) hLv))
  have hR_eq : Γ4 ⊢[PRAAx] coeffScale p4 I4 one (inst2 φ (coeffMul p4 G4 R4 S4
      (coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 shiftExp4))
      (coeffPower p4 G4 R4 S4 (coeffPower p4 G4 R4 S4 Z4 eH4) r4)) y4) ≐
      coeffScale p4 I4 one (inst2 φ (coeffMul p4 G4 R4 S4 A₀4
        (coeffPower p4 G4 R4 S4 Z4 (rem (p4 * ux + uv) (M4 * H4)))) y4) :=
    scalar_right_congr p4 I4 one (congrInst2 φ hRHS_eq (.eqRefl y4))
  have hfin := hL_eq.eqTrans (hinst.eqTrans hR_eq.eqSymm)
  have h_sp := hfin; simp only [L_unit, ZH, A₀', shiftExp, shiftExp4, c, c4, r4, p4, G4, R4, S4, Z4, M4, H4,
    A₀4, I4, S₁4, y4, a4, L4, u₀4, eM4, eH4, x, v, sh4, sh2, Syn.shift,
    subst_crtUnitSeq, subst_coeffMul, subst_coeffPower, subst_ap2, PTm.subst_add,
    PTm.subst_mul, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp

/-- Prefix-truncation specialization of `composite_unit_label_first_visible_obstruction`. -/
theorem composite_unit_label_prefix_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p G R S Z M H A₀ I S₁ a L_seq u₀ v₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hM : Γ ⊢[PRAAx] le one M) (ndHM : Γ ⊢[PRAAx] neg (dvd H M))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hI : Γ ⊢[PRAAx] le two I) (hIG : Γ ⊢[PRAAx] le I G)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z (M * H))
    (hu₀1 : Γ ⊢[PRAAx] le one u₀) (hu₀g : Γ ⊢[PRAAx] gcd u₀ (M * H) ≐ one)
    (huvM : Γ ⊢[PRAAx] rem u₀ M ≐ rem v₀ M)
    (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G R S A₀ (coeffPower p G R S Z (rem (p * u₀ + v₀) (M * H)))) (pairT p I)) k₀))) :
    Γ ⊢[PRAAx] neg (r0UnitSingleFormEq prefixMapBody p G R S Z (M * H) A₀ I S₁ (pairT p I) a L_seq) :=
  composite_unit_label_first_visible_obstruction prefixMapBody p G R S Z M H A₀ I S₁ (pairT p I)
    a L_seq u₀ v₀ k₀ hp hH ndpH ndHp hM ndHM hG hR hI hsep
    (prefix_linear_vec_map p G I (le_trans Common.one_le_two hp.andE₁) hIG)
    hu₀1 hu₀g huvM hk₀ hnz

omit [Coefficients] in
private theorem p3_H5_M2_hyps :
    Γ ⊢[PRAAx] prime (three : PTm n) ⋏ prime (num 5) ⋏
      neg (dvd (three : PTm n) (num 5)) ⋏ neg (dvd (num 5 : PTm n) (pred three)) ⋏
      neg (dvd (num 5 : PTm n) two) ⋏ neg (dvd (two : PTm n) (num 5)) := by
  have h5_3 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ three * one + two := by
    apply deriveNat; ipra_simps; norm_num
  have hrem53 : Γ ⊢[PRAAx] rem (num 5 : PTm n) three ≐ two :=
    (div_mod_unique_at (.eqRefl three) h5_3 (le_refl (three : PTm n))).andE₂
  have nd35 : Γ ⊢[PRAAx] neg (dvd (three : PTm n) (num 5)) :=
    .impI (succ_ne_zero (hrem53.wk.eqSymm.eqTrans Prf.hyp0))
  have h5_pos : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := by
    apply deriveNat; ipra_simps; norm_num
  have h2_5 : Γ ⊢[PRAAx] lt (two : PTm n) (num 5) := by
    have he : Γ ⊢[PRAAx] succ (two : PTm n) + two ≐ num 5 := by
      apply deriveNat; ipra_simps; norm_num
    exact le_congr (.eqRefl (succ two)) he (le_add_right (succ two) two)
  have hrem25 : Γ ⊢[PRAAx] rem (two : PTm n) (num 5) ≐ two :=
    (Division.div_mod_of_lt h5_pos h2_5).andE₂
  have nd52 : Γ ⊢[PRAAx] neg (dvd (num 5 : PTm n) two) :=
    .impI (succ_ne_zero (hrem25.wk.eqSymm.eqTrans Prf.hyp0))
  have nd5_pred3 : Γ ⊢[PRAAx] neg (dvd (num 5 : PTm n) (pred three)) :=
    .impI (succ_ne_zero ((congrAp2 remF (pred_succ two) (.eqRefl (num 5)) |>.eqTrans hrem25).wk.eqSymm.eqTrans Prf.hyp0))
  have h5_2 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ two * two + one := by
    apply deriveNat; ipra_simps; norm_num
  have hrem52 : Γ ⊢[PRAAx] rem (num 5 : PTm n) two ≐ one :=
    (div_mod_unique_at (.eqRefl two) h5_2 (le_refl (two : PTm n))).andE₂
  have nd25 : Γ ⊢[PRAAx] neg (dvd (two : PTm n) (num 5)) :=
    .impI (succ_ne_zero (hrem52.wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI prime_three (.andI prime_five (.andI nd35 (.andI nd5_pred3 (.andI nd52 nd25))))

/-- Unconditional composite-modulus (`p = 3, H_c = 10 = 2 * 5`) unit-label prefix-truncation
obstruction: using `Z_{10} := 2 · Z_I = -Z_I` in the 4-site fifth-cyclotomic residue packet of
width `G = 4 I_t` (`10 ∣ 3^4 - 1 = 80`), no single form `a · L_u^3 · L_v` in `R₀ = 𝔽₃[X]/(X^I_v)`
(`2 ≤ I_v ≤ G`) can match the prefix truncation of `Z_{10}^{3 u + v}` even when tested **only**
on the four unit labels `u, v ∈ {1, 3, 7, 9}` (`gcd(u, 10) = 1`)! -/
theorem four_site_composite_unit_prefix_obstruction_p3_H10
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (G N I_t T S₀ m I_v S₁ a L_seq : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I_t * four ≐ G)
    (hI_t : Γ ⊢[PRAAx] le one I_t) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I_t (pw three m))
    (hI_v : Γ ⊢[PRAAx] le two I_v) (hIG : Γ ⊢[PRAAx] le I_v G) :
    let p := (three : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p four one
    let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_5 := packedEval p G rI T w_I four Z_k
    let Z_10 := coeffScale p G (pred p) Z_5
    Γ ⊢[PRAAx] neg (r0UnitSingleFormEq prefixMapBody p G rI T Z_10 (two * num 5)
      (coeffUnit p G rI T) I_v S₁ (pairT p I_v) a L_seq) := by
  intro p A Z_k rI w_I Z_5 Z_10
  have hy := p3_H5_M2_hyps (n := n) (Γ := Γ)
  have h3_2 := hy.andE₁.andE₁
  have h3_1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two h3_2
  have hG1 := le_trans Common.one_le_two hG
  have hIv1 := le_trans Common.one_le_two hI_v
  have h4N : Γ ⊢[PRAAx] lt four N :=
    lt_of_le_of_lt (le_trans (le_congr (one_mul four) hGI (mul_le_mul_right four hI_t))
      (le_succ_self G)) sizeG
  have hR : Γ ⊢[PRAAx] lt rI (pw p G) :=
    generator_relation_lt p G (substitutionVector p G N A I_t (coeffZero p G)) h3_1
  have h4_2 : Γ ⊢[PRAAx] le two (four : PTm n) := le_trans (le_succ_self two) (le_succ_self three)
  have hsep5 := tower_residue_separated_powers p G N A I_t four T S₀ m (num 5) Z_k
    hy.andE₁ hG hGI hI_t sizeG h4_2
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N)
  have h5_1 : Γ ⊢[PRAAx] le one (num 5 : PTm n) := le_trans Common.one_le_two hy.andE₂.andE₁.andE₁
  have hsep10 := separated_powers_neg_double p G rI T Z_5 (num 5) hy.andE₁ (le_refl three)
    hG1 hR h5_1 hy.andE₂.andE₂.andE₂.andE₂.andE₂ hsep5
  -- Witness unit pair `(u₀, v₀) = (7, 9)` of `10 = 2 * 5`: `3 * 7 + 9 = 30 ≡ 0 (mod 10)`.
  let u₀ := (num 7 : PTm n)
  let v₀ := (num 9 : PTm n)
  have hu₀1 : Γ ⊢[PRAAx] le one u₀ := by
    have he : Γ ⊢[PRAAx] (one : PTm n) + num 6 ≐ num 7 := by apply deriveNat; ipra_simps; norm_num
    exact le_congr (.eqRefl one) he (le_add_right one (num 6))
  have h7_2 : Γ ⊢[PRAAx] rem (num 7 : PTm n) two ≐ one :=
    (div_mod_unique_at (.eqRefl two)
      (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] num 7 ≐ two * three + one)
      (le_refl two)).andE₂
  have h9_2 : Γ ⊢[PRAAx] rem (num 9 : PTm n) two ≐ one :=
    (div_mod_unique_at (.eqRefl two)
      (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] num 9 ≐ two * four + one)
      (le_refl two)).andE₂
  have huvM : Γ ⊢[PRAAx] rem u₀ two ≐ rem v₀ two := h7_2.eqTrans h9_2.eqSymm
  have hnd2_7 : Γ ⊢[PRAAx] neg (dvd (two : PTm n) u₀) :=
    .impI (succ_ne_zero (h7_2.wk.eqSymm.eqTrans Prf.hyp0))
  have h7_5 : Γ ⊢[PRAAx] rem (num 7 : PTm n) (num 5) ≐ two := by
    have h5p : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := by apply deriveNat; ipra_simps; norm_num
    have h25 : Γ ⊢[PRAAx] lt (two : PTm n) (num 5) := by
      have he : Γ ⊢[PRAAx] succ (two : PTm n) + two ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
      exact le_congr (.eqRefl (succ two)) he (le_add_right (succ two) two)
    exact (div_mod_unique_at h5p
      (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] num 7 ≐ num 5 * one + two) h25).andE₂
  have hnd5_7 : Γ ⊢[PRAAx] neg (dvd (num 5 : PTm n) u₀) :=
    .impI (succ_ne_zero (h7_5.wk.eqSymm.eqTrans Prf.hyp0))
  have hu₀g : Γ ⊢[PRAAx] gcd u₀ (two * num 5) ≐ one :=
    coprime_mul_right hu₀1 (coprime_prime_right hu₀1 prime_two_local hnd2_7)
      (coprime_prime_right hu₀1 hy.andE₂.andE₁ hnd5_7)
  have h10_pos : Γ ⊢[PRAAx] (two : PTm n) * num 5 ≐ succ (num 9) := by
    apply deriveNat; ipra_simps; norm_num
  have h0_10 : Γ ⊢[PRAAx] lt (zero : PTm n) (two * num 5) :=
    lt_congr (.eqRefl zero) h10_pos.eqSymm (Order.lt_succ_of_le (zero_le (num 9)))
  have hrem30 : Γ ⊢[PRAAx] rem (p * u₀ + v₀) (two * num 5) ≐ zero :=
    (div_mod_unique_at h10_pos
      (by apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] three * num 7 + num 9 ≐ (two * num 5) * three + zero) h0_10).andE₂
  have hk₀ : Γ ⊢[PRAAx] lt zero I_v := lt_of_lt_of_le (le_refl one) hIv1
  have hunit := coord_zero_on_unit p G rI T h3_2 hG1 hR
  have hmul_u : Γ ⊢[PRAAx] coeffMul p G rI T (coeffUnit p G rI T)
      (coeffPower p G rI T Z_10 (rem (p * u₀ + v₀) (two * num 5))) ≐ coeffUnit p G rI T :=
    (mul_pair_congr p G rI T (.eqRefl _)
      ((coeff_power_congr p G rI T (.eqRefl Z_10) hrem30).eqTrans
        (coeff_power_zero p G rI T Z_10))).eqTrans
      (unit_square p G rI T h3_2 hG1 hR)
  have hsc_e : Γ ⊢[PRAAx] entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T)
        (coeffPower p G rI T Z_10 (rem (p * u₀ + v₀) (two * num 5)))) (pairT p I_v)) zero ≐
      rem (entry (coeffUnit p G rI T) zero) p := by
    refine (entry_congr ((congrInst2 prefixMapBody hmul_u (.eqRefl (pairT p I_v))).eqTrans
      (inst2_prefixMapBody p I_v (coeffUnit p G rI T))) (.eqRefl zero)).eqTrans ?_
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at p I_v one (coeffUnit p G rI T) zero hk₀).eqTrans
      (congrAp2 remF (one_mul _) (.eqRefl p))
  have hrem1 : Γ ⊢[PRAAx] rem (entry (coeffUnit p G rI T) zero) p ≐ one :=
    (congrAp2 remF hunit.andE₁ (.eqRefl p)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le h3_1) h3_2).andE₂
  have hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T)
        (coeffPower p G rI T Z_10 (rem (p * u₀ + v₀) (two * num 5)))) (pairT p I_v)) zero)) := by
    refine .impI ?_
    have hd1 : _ ⊢[PRAAx] rem (one : PTm n) p ≐ zero :=
      (congrAp2 remF (hsc_e.wk.eqTrans hrem1.wk).eqSymm (.eqRefl p)).eqTrans Prf.hyp0
    have h10 : _ ⊢[PRAAx] (one : PTm n) ≐ zero :=
      (Division.div_mod_of_lt (Common.pos_of_one_le h3_1.wk) h3_2.wk).andE₂.eqSymm.eqTrans hd1
    exact succ_ne_zero h10
  exact composite_unit_label_prefix_obstruction p G rI T Z_10 two (num 5)
    (coeffUnit p G rI T) I_v S₁ a L_seq u₀ v₀ zero
    hy.andE₁ hy.andE₂.andE₁ hy.andE₂.andE₂.andE₁ hy.andE₂.andE₂.andE₂.andE₁
    Common.one_le_two hy.andE₂.andE₂.andE₂.andE₂.andE₁ hG1 hR hI_v hIG hsep10
    hu₀1 hu₀g huvM hk₀ hnz

end CompositeModulusObstruction

/-! ## Section 3: Ramified Odd-`p` Quadratic-Polar First-Visible-Coefficient Obstruction -/

section RamifiedQuadraticPolarObstruction

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem r0_sq_eq_mul [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] coeffPower p I zero S B two ≐ coeffMul p I zero S B B := by
  have hp1 := le_trans Common.one_le_two hp
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have hpow1 : Γ ⊢[PRAAx] coeffPower p I zero S B one ≐ coeffScale p I one B :=
    (coeff_power_succ p I zero S B zero).eqTrans
      ((mul_pair_congr p I zero S (coeff_power_zero p I zero S B) (.eqRefl B)).eqTrans
        (monic_unit_action p I zero S B hp hI hR0))
  exact (coeff_power_succ p I zero S B one).eqTrans
    ((mul_pair_congr p I zero S hpow1 (.eqRefl B)).eqTrans
      ((coeff_scalar_left p I zero S one B B hp1).eqTrans
        (one_product p I zero S B B hp1)))

/-- Exact quadratic polar bilinear identity in `R₀ = 𝔽_p[X]/(X^I)`:
`a · (L_u + L_v)^2 - a · L_u^2 - a · L_v^2 = 2 · a · L_u · L_v`,
accounting explicitly for the factor of `2` in `sections/rh_field.tex` (line 41). -/
theorem r0_quadratic_polar_identity [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) :
    let sq := fun x => coeffPower p I zero S x two
    let qSum := coeffMul p I zero S a (sq (coeffAdd p I Lu Lv))
    let qU := coeffMul p I zero S a (sq Lu)
    let qV := coeffMul p I zero S a (sq Lv)
    Γ ⊢[PRAAx] coeffSub p I (coeffSub p I qSum qU) qV ≐
      coeffScale p I two (coeffMul p I zero S a (coeffMul p I zero S Lu Lv)) := by
  intro sq qSum qU qV
  have hp1 := le_trans Common.one_le_two hp
  let uu := coeffMul p I zero S Lu Lu
  let uv := coeffMul p I zero S Lu Lv
  let vu := coeffMul p I zero S Lv Lu
  let vv := coeffMul p I zero S Lv Lv
  have hsum_sq : Γ ⊢[PRAAx] sq (coeffAdd p I Lu Lv) ≐
      coeffAdd p I (coeffAdd p I uu uv) (coeffAdd p I uv vv) := by
    refine (r0_sq_eq_mul p I S (coeffAdd p I Lu Lv) hp hI).eqTrans ?_
    refine (add_mul_vec p I zero S Lu Lv (coeffAdd p I Lu Lv) hp1).eqTrans ?_
    exact sum_congr p I (mul_add_vec p I zero S Lu Lu Lv hp1)
      ((mul_add_vec p I zero S Lv Lu Lv hp1).eqTrans
        (sum_congr p I (coeff_mul_comm p I zero S Lv Lu hp1 hI) (.eqRefl vv)))
  let auv := coeffMul p I zero S a uv
  have hqU_eq : Γ ⊢[PRAAx] qU ≐ coeffMul p I zero S a uu :=
    mul_pair_congr p I zero S (.eqRefl a) (r0_sq_eq_mul p I S Lu hp hI)
  have hqV_eq : Γ ⊢[PRAAx] qV ≐ coeffMul p I zero S a vv :=
    mul_pair_congr p I zero S (.eqRefl a) (r0_sq_eq_mul p I S Lv hp hI)
  have hauv_red : Γ ⊢[PRAAx] coeffScale p I one auv ≐ auv := one_product p I zero S a uv hp1
  have hqU_red : Γ ⊢[PRAAx] coeffScale p I one qU ≐ qU := one_product p I zero S a (sq Lu) hp1
  have hqV_red : Γ ⊢[PRAAx] coeffScale p I one qV ≐ qV := one_product p I zero S a (sq Lv) hp1
  have h2auv_red : Γ ⊢[PRAAx] coeffScale p I one (coeffScale p I two auv) ≐ coeffScale p I two auv :=
    coeff_scale_one_scale p I two auv hp1
  have hqSum_exp : Γ ⊢[PRAAx] qSum ≐
      coeffAdd p I (coeffAdd p I (coeffScale p I two auv) qU) qV := by
    refine (mul_pair_congr p I zero S (.eqRefl a) hsum_sq).eqTrans ?_
    refine (mul_add_vec p I zero S a (coeffAdd p I uu uv) (coeffAdd p I uv vv) hp1).eqTrans ?_
    refine (sum_congr p I
      ((mul_add_vec p I zero S a uu uv hp1).eqTrans (sum_congr p I hqU_eq.eqSymm (.eqRefl auv)))
      ((mul_add_vec p I zero S a uv vv hp1).eqTrans (sum_congr p I (.eqRefl auv) hqV_eq.eqSymm))).eqTrans ?_
    refine (add_assoc_vec p I (coeffAdd p I qU auv) auv qV hp1).eqSymm.eqTrans ?_
    refine sum_congr p I ?_ (.eqRefl qV)
    exact (add_assoc_vec p I qU auv auv hp1).eqTrans
      ((sum_congr p I (.eqRefl qU) (coeff_scale_two_of_red p I auv hp1 hauv_red).eqSymm).eqTrans
        (add_comm_vec p I qU (coeffScale p I two auv)))
  have hsub1 : Γ ⊢[PRAAx] coeffSub p I qSum qU ≐ coeffAdd p I (coeffScale p I two auv) qV := by
    have hsw : Γ ⊢[PRAAx] qSum ≐ coeffAdd p I (coeffAdd p I (coeffScale p I two auv) qV) qU :=
      hqSum_exp.eqTrans
        ((add_assoc_vec p I (coeffScale p I two auv) qU qV hp1).eqTrans
          ((sum_congr p I (.eqRefl _) (add_comm_vec p I qU qV)).eqTrans
            (add_assoc_vec p I (coeffScale p I two auv) qV qU hp1).eqSymm))
    exact (coeffSub_congr p I hsw (.eqRefl qU)).eqTrans
      (coeff_add_sub_cancel_of_red p I _ qU hp1
        (coeff_scale_one_add p I _ qV hp1 h2auv_red hqV_red) hqU_red)
  exact (coeffSub_congr p I hsub1 (.eqRefl qV)).eqTrans
    (coeff_add_sub_cancel_of_red p I (coeffScale p I two auv) qV hp1 h2auv_red hqV_red)

/-- Leading-order `X^{s + 2 t}` factorization of the ramified polar form `2 · a · L_u · L_v`
in `R₀ = 𝔽_p[X]/(X^I)`. -/
theorem r0_ramified_polar_factor [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0)))) :
    let X := basis p I one
    let M := coeffScale p I two (coeffMul p I zero S a (coeffMul p I zero S Lu Lv))
    let tail := coeffScale p I two (coeffMul p I zero S (r0Tail a s I)
      (coeffMul p I zero S (r0Tail Lu t I) (r0Tail Lv t I)))
    Γ ⊢[PRAAx] M ≐ coeffMul p I zero S (coeffPower p I zero S X (s + two * t)) tail := by
  intro X M tail
  have hp1 := le_trans Common.one_le_two hp
  have hI1 := le_trans Common.one_le_two hI
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have ha_sp := r0_split_order p I S a s hp hI hord_a
  have hu_sp := r0_split_order p I S Lu t hp hI hord_u
  have hv_sp := r0_split_order p I S Lv t hp hI hord_v
  have ha_red : Γ ⊢[PRAAx] coeffMul p I zero S a (coeffMul p I zero S Lu Lv) ≐
      coeffMul p I zero S (coeffScale p I one a)
        (coeffMul p I zero S (coeffScale p I one Lu) (coeffScale p I one Lv)) := by
    have h1 : Γ ⊢[PRAAx] coeffMul p I zero S a (coeffMul p I zero S Lu Lv) ≐
        coeffMul p I zero S (coeffScale p I one a) (coeffMul p I zero S Lu Lv) :=
      (one_product p I zero S a _ hp1).eqSymm.eqTrans
        (coeff_scalar_left p I zero S one a _ hp1).eqSymm
    have h2 : Γ ⊢[PRAAx] coeffMul p I zero S Lu Lv ≐
        coeffMul p I zero S (coeffScale p I one Lu) (coeffScale p I one Lv) :=
      (one_product p I zero S Lu Lv hp1).eqSymm.eqTrans
        ((coeff_scalar_left p I zero S one Lu Lv hp1).eqSymm.eqTrans
          ((one_product p I zero S (coeffScale p I one Lu) Lv hp1).eqSymm.eqTrans
            (coeff_scalar_right p I zero S one (coeffScale p I one Lu) Lv hp1 hI1).eqSymm))
    exact h1.eqTrans (mul_pair_congr p I zero S (.eqRefl _) h2)
  let a' := r0Tail a s I
  let u' := r0Tail Lu t I
  let v' := r0Tail Lv t I
  let Xt := coeffPower p I zero S X t
  have hgrp_uv : Γ ⊢[PRAAx] coeffMul p I zero S (coeffMul p I zero S Xt u')
      (coeffMul p I zero S Xt v') ≐
      coeffMul p I zero S (coeffPower p I zero S X (t + t)) (coeffMul p I zero S u' v') :=
    (coeff_mul_pair_swap p I zero S Xt u' Xt v' hp hI1 hR0).eqTrans
      (mul_pair_congr p I zero S (coeff_power_add p I zero S X t t hp hI1 hR0).eqSymm (.eqRefl _))
  have hgrp_all : Γ ⊢[PRAAx] coeffMul p I zero S
      (coeffMul p I zero S (coeffPower p I zero S X s) a')
      (coeffMul p I zero S (coeffPower p I zero S X (t + t)) (coeffMul p I zero S u' v')) ≐
      coeffMul p I zero S (coeffPower p I zero S X (s + two * t))
        (coeffMul p I zero S a' (coeffMul p I zero S u' v')) :=
    (coeff_mul_pair_swap p I zero S (coeffPower p I zero S X s) a'
      (coeffPower p I zero S X (t + t)) (coeffMul p I zero S u' v') hp hI1 hR0).eqTrans
      (mul_pair_congr p I zero S
        ((coeff_power_add p I zero S X s (t + t) hp hI1 hR0).eqSymm.eqTrans
          (coeff_power_congr p I zero S (.eqRefl X)
            (by ipra_ring : Γ ⊢[PRAAx] s + (t + t) ≐ s + two * t)))
        (.eqRefl _))
  have hprod_eq : Γ ⊢[PRAAx] coeffMul p I zero S a (coeffMul p I zero S Lu Lv) ≐
      coeffMul p I zero S (coeffPower p I zero S X (s + two * t))
        (coeffMul p I zero S a' (coeffMul p I zero S u' v')) :=
    ha_red.eqTrans ((mul_pair_congr p I zero S ha_sp
      ((mul_pair_congr p I zero S hu_sp hv_sp).eqTrans hgrp_uv)).eqTrans hgrp_all)
  exact (scalar_right_congr p I two hprod_eq).eqTrans
    (coeff_scalar_right p I zero S two (coeffPower p I zero S X (s + two * t)) _ hp1 hI1).eqSymm

/-- Every coordinate strictly below `s + 2 * t` of `2 · a · L_u · L_v` in `R₀` vanishes modulo `p`. -/
theorem r0_ramified_polar_below_zero
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0))))
    (hjI : Γ ⊢[PRAAx] lt j I) (hjk : Γ ⊢[PRAAx] lt j (s + two * t)) :
    Γ ⊢[PRAAx] dvd p (entry (coeffScale p I two
      (coeffMul p I zero S a (coeffMul p I zero S Lu Lv))) j) := by
  let tail := coeffScale p I two (coeffMul p I zero S (r0Tail a s I)
    (coeffMul p I zero S (r0Tail Lu t I) (r0Tail Lv t I)))
  have hfac := r0_ramified_polar_factor p I S a Lu Lv s t hp hI hord_a hord_u hord_v
  have hz := r0_mul_power_coord_zero p I S (s + two * t) tail j hp hI hjI hjk
  exact (congrAp2 remF (entry_congr hfac (.eqRefl j)) (.eqRefl p)).eqTrans hz

private theorem r0_mul_coord_zero_via_lead
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S B C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le two I) :
    Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S B C) zero) p ≐
      rem (entry B zero * entry C zero) p := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hI1 := le_trans Common.one_le_two hI
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have h0I : Γ ⊢[PRAAx] lt zero I := lt_of_lt_of_le (le_refl one) hI1
  have hvac : ∀ (A : PTm n), Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (zero : PTm n)) ⟶
      lt (var 0) (Syn.shift I) ⟶ dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    intro A
    refine .allI (.impI ?_)
    rw [shift_zero_tm]
    exact .botE _ (succ_ne_zero (le_antisymm Prf.hyp0 (zero_le _)))
  have hk0 : Γ ⊢[PRAAx] (zero : PTm n) + (p + one) * zero ≐ zero := by ipra_ring
  let U := coeffUnit p I zero S
  have hlead := r0_single_form_leading_coord p I S B U C zero zero hp hI
    (hvac B) (hvac U) (hvac C) (lt_congr hk0.eqSymm (.eqRefl I) h0I)
  have hU_pow : Γ ⊢[PRAAx] coeffMul p I zero S B
      (coeffMul p I zero S (coeffPower p I zero S U p) C) ≐ coeffMul p I zero S B C := by
    have h1 : Γ ⊢[PRAAx] coeffMul p I zero S (coeffPower p I zero S U p) C ≐ coeffScale p I one C :=
      (mul_pair_congr p I zero S (coeff_unit_power p I zero S p hp2 hI1 hR0) (.eqRefl C)).eqTrans
        (monic_unit_action p I zero S C hp2 hI1 hR0)
    exact (mul_pair_congr p I zero S (.eqRefl B) h1).eqTrans
      ((coeff_scalar_right p I zero S one B C hp1 hI1).eqTrans
        (one_product p I zero S B C hp1))
  have hU0 := (coord_zero_on_unit p I zero S hp2 hI1 hR0).andE₁
  exact (congrAp2 remF (entry_congr hU_pow.eqSymm hk0.eqSymm) (.eqRefl p)).eqTrans
    (hlead.eqTrans (congrAp2 remF
      ((congrMul (congrMul (.eqRefl _) hU0) (.eqRefl _)).eqTrans (by ipra_ring)) (.eqRefl p)))

/-- Leading nonzero coordinate formula for the ramified polar form `2 · a · L_u · L_v` in `R₀`
at `k = s + 2 * t < I`: `rem (entry (2 · a · L_u · L_v) (s + 2 t)) p = rem (2 * a_s * L_{u,t} * L_{v,t}) p`. -/
theorem r0_ramified_polar_leading_coord
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0))))
    (hkI : Γ ⊢[PRAAx] lt (s + two * t) I) :
    let k := s + two * t
    Γ ⊢[PRAAx] rem (entry (coeffScale p I two
        (coeffMul p I zero S a (coeffMul p I zero S Lu Lv))) k) p ≐
      rem (two * entry a s * entry Lu t * entry Lv t) p := by
  intro k
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  have h0I : Γ ⊢[PRAAx] lt zero I := lt_of_lt_of_le (le_refl one) (le_trans Common.one_le_two hI)
  let a' := r0Tail a s I
  let u' := r0Tail Lu t I
  let v' := r0Tail Lv t I
  let core := coeffMul p I zero S a' (coeffMul p I zero S u' v')
  let tail := coeffScale p I two core
  have hfac := r0_ramified_polar_factor p I S a Lu Lv s t hp2 hI hord_a hord_u hord_v
  have hsh := r0_mul_power_coord_shift p I S k tail k hp2 hI hkI (le_refl k)
  have hstep1 : Γ ⊢[PRAAx] rem (entry (coeffScale p I two
      (coeffMul p I zero S a (coeffMul p I zero S Lu Lv))) k) p ≐ rem (entry tail zero) p :=
    (congrAp2 remF (entry_congr hfac (.eqRefl k)) (.eqRefl p)).eqTrans
      (hsh.eqTrans (congrAp2 remF (entry_congr (.eqRefl tail) (monus_self k)) (.eqRefl p)))
  have htail0 : Γ ⊢[PRAAx] rem (entry tail zero) p ≐ rem (two * entry core zero) p := by
    dsimp only [tail]
    rw [CoordinateCoefficients.coordinate_scale]
    exact (congrAp2 remF (scalar_vector_at p I two core zero h0I) (.eqRefl p)).eqTrans (rem_idem hp1)
  have hmul1 := r0_mul_coord_zero_via_lead p I S a' (coeffMul p I zero S u' v') hp hI
  have hmul2 := r0_mul_coord_zero_via_lead p I S u' v' hp hI
  have ha0 : Γ ⊢[PRAAx] entry a' zero ≐ entry a s :=
    (r0_tail_at a s I zero h0I).eqTrans (entry_congr (.eqRefl a) (add_zero s))
  have hu0 : Γ ⊢[PRAAx] entry u' zero ≐ entry Lu t :=
    (r0_tail_at Lu t I zero h0I).eqTrans (entry_congr (.eqRefl Lu) (add_zero t))
  have hv0 : Γ ⊢[PRAAx] entry v' zero ≐ entry Lv t :=
    (r0_tail_at Lv t I zero h0I).eqTrans (entry_congr (.eqRefl Lv) (add_zero t))
  have hcore0 : Γ ⊢[PRAAx] rem (entry core zero) p ≐
      rem (entry a s * (entry Lu t * entry Lv t)) p :=
    hmul1.eqTrans (rem_mul_congr_both hp_pos (congrAp2 remF ha0 (.eqRefl p))
      (hmul2.eqTrans (rem_mul_congr_both hp_pos (congrAp2 remF hu0 (.eqRefl p))
        (congrAp2 remF hv0 (.eqRefl p)))))
  exact hstep1.eqTrans (htail0.eqTrans
    ((rem_mul_congr_both hp_pos (.eqRefl (rem two p)) hcore0).eqTrans
      (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] two * (entry a s * (entry Lu t * entry Lv t)) ≐
        two * entry a s * entry Lu t * entry Lv t) (.eqRefl p))))

/-- Equality in `R₀ = 𝔽_p[X]/(X^I)` between the ramified quadratic polar form
`2 · a · L_u · L_v` and `φ(A₀ · Z^{(u + v) mod H}, y)` (`e = 0`, trivial conjugation on the
residue, `sections/rh_field.tex` lines 41, 139, 187) on `1 ≤ u, v < H`. -/
def r0RamifiedPolarEq (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift H) ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift H)) ⟶
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) two
        (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
          (Syn.shift (Syn.shift a))
          (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
            (entry (Syn.shift (Syn.shift L_seq)) (var 1))
            (entry (Syn.shift (Syn.shift L_seq)) (var 0)))) ≐
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (inst2 φ (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift A₀))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
              (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Z))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift H)))))
          (Syn.shift (Syn.shift y)))))
omit [Coefficients] in
ipra_subst r0RamifiedPolarEq [subst_le, subst_lt, subst_coeffScale, subst_coeffMul, subst_coeffPower,
  subst_entry, subst_inst2, subst_ap2, two, one, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
  Syn.subst_shift, Syn.shift_subst]

private theorem r0_ramified_polar_at (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq u v : PTm n)
    (heq : Γ ⊢[PRAAx] r0RamifiedPolarEq φ p G R S Z H A₀ I S₁ y a L_seq)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H)
    (hv1 : Γ ⊢[PRAAx] le one v) (hvH : Γ ⊢[PRAAx] lt v H) :
    Γ ⊢[PRAAx] coeffScale p I two (coeffMul p I zero S₁ a
        (coeffMul p I zero S₁ (entry L_seq u) (entry L_seq v))) ≐
      coeffScale p I one (inst2 φ (coeffMul p G R S A₀
        (coeffPower p G R S Z (rem (u + v) H))) y) := by
  unfold r0RamifiedPolarEq at heq
  have h1 := heq.allE u
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale,
    subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2, two, one,
    PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := ((h1.impE hu1).impE huH).allE v
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale, subst_coeffMul,
    subst_coeffPower, subst_entry, subst_inst2, subst_ap2, PTm.subst_add,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  exact (h2.impE hv1).impE hvH

private theorem rem_eq_of_scale_two_one [CoordinateCoefficients]
    (p I A B k : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (heq : Γ ⊢[PRAAx] coeffScale p I two A ≐ coeffScale p I one B)
    (hk : Γ ⊢[PRAAx] lt k I) :
    Γ ⊢[PRAAx] rem (entry (coeffScale p I two A) k) p ≐ rem (entry B k) p := by
  have he := congrAp2 remF (entry_congr heq (.eqRefl k)) (.eqRefl p)
  have hR : Γ ⊢[PRAAx] rem (entry (coeffScale p I one B) k) p ≐ rem (entry B k) p := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (congrAp2 remF ((scalar_vector_at p I one B k hk).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p)))
      (.eqRefl p)).eqTrans (rem_idem hp)
  exact he.eqTrans hR

omit [Coefficients] in
private theorem inst2_coordAfter_eq (φ : PTm 2) (B y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordAfter φ) B (pairT y k) ≐ entry (inst2 φ B y) k := by
  unfold coordAfter
  rw [show inst2 (entry (inst2 φ (var 0) (fstT (var 1))) (sndT (var 1))) B (pairT y k) =
    Syn.subst ![B, pairT y k] (entry (inst2 φ (var 0) (fstT (var 1))) (sndT (var 1))) from rfl]
  simp only [subst_entry, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (congrInst2 φ (.eqRefl B) (fst_pair y k)) (snd_pair y k)

private def ramNzCoordBody : PTm 2 :=
  monus one (rem (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

omit [Coefficients] in
private theorem ramNzCoordBody_zero_iff (a p i : PTm n) :
    ((Γ ⊢[PRAAx] inst2 ramNzCoordBody i (pairT a p) ≐ zero) → (Γ ⊢[PRAAx] neg (dvd p (entry a i)))) ∧
    ((Γ ⊢[PRAAx] neg (inst2 ramNzCoordBody i (pairT a p) ≐ zero)) → (Γ ⊢[PRAAx] dvd p (entry a i))) := by
  have hev : Γ ⊢[PRAAx] inst2 ramNzCoordBody i (pairT a p) ≐ monus one (rem (entry a i) p) := by
    simp only [ramNzCoordBody, inst2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subst_ap2,
      subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrMonus (.eqRefl one) (congrAp2 remF (entry_congr (fst_pair a p) (.eqRefl i)) (snd_pair a p))
  refine ⟨fun hz => .impI ?_, fun hne => ?_⟩
  · have hm : ((dvd p (entry a i)) :: Γ) ⊢[PRAAx] monus one zero ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0.eqSymm).eqTrans (hev.wk.eqSymm.eqTrans hz.wk)
    exact succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans hm)
  · refine .orE (zero_or_succ (rem (entry a i) p)) Prf.hyp0 ?_
    have hz' : ((rem (entry a i) p ≐ succ (pred (rem (entry a i) p))) :: Γ) ⊢[PRAAx]
        monus one (rem (entry a i) p) ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
    exact .botE _ (hne.wk.impE (hev.wk.eqTrans hz'))

private def ramRowSumBody : PTm 2 :=
  rem (entry (entry (fstT (fstT (var 1))) (succ (var 0))) (sndT (var 1))) (sndT (fstT (var 1)))

omit [Coefficients] in
private theorem inst2_ramRowSumBody (L_seq p i u : PTm n) :
    Γ ⊢[PRAAx] inst2 ramRowSumBody u (pairT (pairT L_seq p) i) ≐ rem (entry (entry L_seq (succ u)) i) p := by
  simp only [ramRowSumBody, inst2, subst_ap2, subst_entry, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 remF (entry_congr (entry_congr
    ((congrFst (fst_pair _ i)).eqTrans (fst_pair L_seq p)) (.eqRefl (succ u))) (snd_pair _ i))
    ((congrSnd (fst_pair _ i)).eqTrans (snd_pair L_seq p))

private def ramNzRowBody : PTm 2 :=
  monus one (ap2 (sumF ramRowSumBody) (pred (sndT (var 1))) (pairT (fstT (var 1)) (var 0)))

omit [Coefficients] in
private theorem ramNzRowBody_eq (L_seq p H i : PTm n) :
    Γ ⊢[PRAAx] inst2 ramNzRowBody i (pairT (pairT L_seq p) H) ≐
      monus one (ap2 (sumF ramRowSumBody) (pred H) (pairT (pairT L_seq p) i)) := by
  simp only [ramNzRowBody, inst2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, PTm.subst_pred,
    subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMonus (.eqRefl one) (congrAp2 (sumF ramRowSumBody)
    (congrPred (snd_pair (pairT L_seq p) H)) (congrPairT (fst_pair (pairT L_seq p) H) (.eqRefl i)))

omit [Coefficients] in
private theorem ram_sum_term_zero_of_sum_zero (g : PTm 2) (M x i : PTm n)
    (hsum : Γ ⊢[PRAAx] ap2 (sumF g) M x ≐ zero) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 g i x ≐ zero := by
  let K := monus M (succ i)
  have hM : Γ ⊢[PRAAx] M ≐ i + (one + K) := (eq_add_of_le hi).eqTrans (by ipra_ring)
  have hs1 := (congrAp2 (sumF g) hM (.eqRefl x)).eqTrans (sum_split g i (one + K) x)
  have hs2 := sum_split (Γ := Γ) (offB g) one K (pairT i x)
  have hmid : Γ ⊢[PRAAx] ap2 (sumF (offB g)) one (pairT i x) ≐ inst2 g i x := by
    refine (sum_succ (offB g) zero (pairT i x)).eqTrans ?_
    refine (congrAdd (sum_zero (offB g) (pairT i x)) (.eqRefl _)).eqTrans ((zero_add _).eqTrans ?_)
    change Γ ⊢[PRAAx] inst2 (offB g) zero (pairT i x) ≐ inst2 g i x
    rw [inst2_offB g zero (pairT i x)]
    exact congrInst2 g ((congrAdd (fst_pair i x) (.eqRefl zero)).eqTrans (add_zero i)) (snd_pair i x)
  have htot : Γ ⊢[PRAAx] ap2 (sumF g) i x +
      (inst2 g i x + ap2 (sumF (offB (offB g))) K (pairT one (pairT i x))) ≐ zero :=
    (congrAdd (.eqRefl _) ((congrAdd hmid (.eqRefl _)).eqSymm.eqTrans hs2.eqSymm)).eqTrans
      (hs1.eqSymm.eqTrans hsum)
  exact add_eq_zero_left (add_eq_zero_left ((add_comm _ _).eqTrans htot))

omit [Coefficients] in
private theorem dvd_row_of_ramNzRowBody_ne (L_seq p H i u : PTm n)
    (hne : Γ ⊢[PRAAx] neg (inst2 ramNzRowBody i (pairT (pairT L_seq p) H) ≐ zero))
    (h1u : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H) :
    Γ ⊢[PRAAx] dvd p (entry (entry L_seq u) i) := by
  let S := ap2 (sumF ramRowSumBody) (pred H) (pairT (pairT L_seq p) i)
  have heq := ramNzRowBody_eq (Γ := Γ) L_seq p H i
  have hS0 : Γ ⊢[PRAAx] S ≐ zero := by
    refine .orE (zero_or_succ S) Prf.hyp0 ?_
    have hz : ((S ≐ succ (pred S)) :: Γ) ⊢[PRAAx] monus one S ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
    exact .botE _ (hne.wk.impE (heq.wk.eqTrans hz))
  have hu_eq : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le h1u
  have hH_pos : Γ ⊢[PRAAx] H ≐ succ (pred H) := Common.pos_of_one_le (le_trans h1u (le_of_lt huH))
  have hpu : Γ ⊢[PRAAx] lt (pred u) (pred H) :=
    le_congr hu_eq (.eqRefl (pred H)) (Order.le_of_lt_succ (lt_congr (.eqRefl u) hH_pos huH))
  have hterm := ram_sum_term_zero_of_sum_zero ramRowSumBody (pred H) (pairT (pairT L_seq p) i) (pred u) hS0 hpu
  exact (congrAp2 remF (entry_congr (entry_congr (.eqRefl L_seq) hu_eq) (.eqRefl i)) (.eqRefl p)).eqTrans
    ((inst2_ramRowSumBody L_seq p i (pred u)).eqSymm.eqTrans hterm)

private def ramNzRowTermBody : PTm 2 := monus one ramRowSumBody

omit [Coefficients] in
private theorem exists_nz_row_of_ramNzRowBody_zero (L_seq p H t : PTm n)
    (hH : Γ ⊢[PRAAx] le two H)
    (hz : Γ ⊢[PRAAx] inst2 ramNzRowBody t (pairT (pairT L_seq p) H) ≐ zero) :
    Γ ⊢[PRAAx] Fm.ex (le one (var 0) ⋏ lt (var 0) (Syn.shift H) ⋏
      neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) (var 0)) (Syn.shift t)))) := by
  let x := pairT (pairT L_seq p) t
  let u₀ := Search.mu ramNzRowTermBody (pred H) x
  have hspec := Search.search_spec (Γ := Γ) (f := ramNzRowTermBody) (pred H) u₀ x
  have hu₀_lt : Γ ⊢[PRAAx] lt u₀ (pred H) := by
    refine .orE (lt_or_eq_of_le hspec.andE₁) Prf.hyp0 ?_
    have hall0 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred H)) ⟶
        inst2 ramRowSumBody (var 0) (Syn.shift x) ≐ zero) := by
      refine .allI (.impI ?_)
      ipra_scope i sh Δ1 shifting [L_seq, p, H, t, u₀, x]
      have hu0_eq : Δ1 ⊢[PRAAx] Syn.shift (pred H) ≐ Search.mu ramNzRowTermBody (Syn.shift (pred H)) x' := by
        have hs : Δ1 ⊢[PRAAx] Syn.shift (pred H) ≐ u₀' :=
          (shift_eq_fm u₀ (pred H) ▸ (Prf.hyp0 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] u₀ ≐ pred H).shift).wk
            (ψ := lt i (Syn.shift (pred H))).eqSymm
        have heq : u₀' = Search.mu ramNzRowTermBody (Syn.shift (pred H)) x' := by
          dsimp only [u₀', u₀, sh, x']; unfold Search.mu; simp only [Syn.shift, subst_ap2]
        exact heq ▸ hs
      have hmin := Search.search_minimal (Γ := Δ1) (f := ramNzRowTermBody) (N := Syn.shift (pred H))
        (i := i) (x := x') (lt_congr (.eqRefl i) hu0_eq Prf.hyp0)
      have hev : Δ1 ⊢[PRAAx] inst2 ramNzRowTermBody i x' ≐ monus one (inst2 ramRowSumBody i x') := by
        unfold ramNzRowTermBody; rw [inst2]; simp only [PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
        exact .eqRefl _
      refine .orE (zero_or_succ (inst2 ramRowSumBody i x')) Prf.hyp0 ?_
      have hz1 : ((inst2 ramRowSumBody i x' ≐ succ (pred (inst2 ramRowSumBody i x'))) :: Δ1) ⊢[PRAAx]
          monus one (inst2 ramRowSumBody i x') ≐ zero :=
        (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
      exact .botE _ (hmin.wk.impE (hev.wk.eqTrans hz1))
    have h_sum_le : ∀ (M : PTm n), ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx]
        le M (pred H) ⟶ ap2 (sumF ramRowSumBody) M x ≐ zero := by
      intro M
      ipra_induct M using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_ap2, PTm.subst_zero, PTm.subst_succ]
      · exact .impI (sum_zero ramRowSumBody _)
      · refine .impI ?_
        let Δstep : List (Fm PTm (n + 1)) :=
          le (succ (var 0)) (Syn.shift (pred H)) ::
            (le (var 0) (Syn.shift (pred H)) ⟶ ap2 (sumF ramRowSumBody) (var 0) (Syn.shift x) ≐ zero) ::
            (u₀ ≐ pred H).shift :: Γ.map Fm.shift
        have hle_s : Δstep ⊢[PRAAx] le (succ (var 0)) (Syn.shift (pred H)) := Prf.hyp0
        have ih : Δstep ⊢[PRAAx] le (var 0) (Syn.shift (pred H)) ⟶
          ap2 (sumF ramRowSumBody) (var 0) (Syn.shift x) ≐ zero := Prf.hyp1
        have hall0' : Δstep ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift (pred H)) ⟶
            inst2 ramRowSumBody (var 0) (Syn.shift x) ≐ zero)).shift := hall0.shift.wk.wk
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
          Syn.subst_var, up_zero, Syn.subst_up_shift, PTm.subst_zero] at hall0'
        have hinst := hall0'.allE (var 0)
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, PTm.subst_zero] at hinst
        exact (sum_succ ramRowSumBody (var 0) (Syn.shift x)).eqTrans
          ((congrAdd (ih.impE (le_trans (le_succ_self (var 0)) hle_s)) (hinst.impE hle_s)).eqTrans (add_zero zero))
    have hs_zero := (h_sum_le (pred H)).impE (le_refl (pred H))
    have hmon : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] monus one (ap2 (sumF ramRowSumBody) (pred H) x) ≐ zero :=
      ((ramNzRowBody_eq L_seq p H t).eqSymm.eqTrans hz).wk
    have hm1 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] monus one zero ≐ zero :=
      (congrMonus (.eqRefl one) hs_zero.eqSymm).eqTrans hmon
    exact .botE _ (succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans hm1))
  have hfound := hspec.andE₂.andE₁.impE hu₀_lt
  have hndvd : Γ ⊢[PRAAx] neg (dvd p (entry (entry L_seq (succ u₀)) t)) := by
    refine .impI ?_
    let Γd : List (Fm PTm n) := dvd p (entry (entry L_seq (succ u₀)) t) :: Γ
    have hterm : Γd ⊢[PRAAx] inst2 ramRowSumBody u₀ (pairT (pairT L_seq p) t) ≐ zero :=
      (inst2_ramRowSumBody L_seq p t u₀).wk.eqTrans Prf.hyp0
    have hev : Γd ⊢[PRAAx] inst2 ramNzRowTermBody u₀ x ≐ monus one zero := by
      unfold ramNzRowTermBody; rw [inst2]; simp only [PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
      exact congrMonus (.eqRefl one) hterm
    exact succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans (hev.eqSymm.eqTrans hfound.wk))
  have hH1 := le_trans Common.one_le_two hH
  have hlt_succ : Γ ⊢[PRAAx] lt (succ u₀) H :=
    lt_congr (.eqRefl (succ u₀)) (Common.pos_of_one_le hH1).eqSymm (Common.succ_le_succ hu₀_lt)
  have h1_succ : Γ ⊢[PRAAx] le one (succ u₀) := Order.lt_succ_of_le (zero_le u₀)
  refine Prf.exI (succ u₀) ?_
  simp only [neg, dvd, one, Fm.subst_and, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt,
    subst_ap2, subst_entry, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift]
  exact .andI h1_succ (.andI hlt_succ hndvd)

private def ramRowSeq (L_seq t H : PTm n) : PTm n :=
  sequence (entry (entry (fstT (var 1)) (var 0)) (sndT (var 1))) H (pairT L_seq t)
omit [Coefficients] in
ipra_subst ramRowSeq [subst_sequence, subst_pairT]

omit [Coefficients] in
private theorem ram_row_seq_at (L_seq t H y : PTm n) (hy : Γ ⊢[PRAAx] lt y H) :
    Γ ⊢[PRAAx] entry (ramRowSeq L_seq t H) y ≐ entry (entry L_seq y) t := by
  refine (sequence_decode _ hy).eqTrans ?_
  simp only [inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (entry_congr (fst_pair L_seq t) (.eqRefl y)) (snd_pair L_seq t)

omit [Coefficients] in
private theorem ram_exists_nonzero_pair_sum_mod (H r₀ : PTm n)
    (hH : Γ ⊢[PRAAx] le three H) (hr₀ : Γ ⊢[PRAAx] lt r₀ H) :
    Γ ⊢[PRAAx] Fm.ex (Fm.ex (
      le one (var 1) ⋏ lt (var 1) (Syn.shift (Syn.shift H)) ⋏
      le one (var 0) ⋏ lt (var 0) (Syn.shift (Syn.shift H)) ⋏
      rem (var 1 + var 0) (Syn.shift (Syn.shift H)) ≐ Syn.shift (Syn.shift r₀))) := by
  have hH2 : Γ ⊢[PRAAx] le two H := le_trans (le_succ_self two) hH
  have hH1 : Γ ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hH_pos := Common.pos_of_one_le hH1
  have h1H : Γ ⊢[PRAAx] lt one H := hH2
  have h2H : Γ ⊢[PRAAx] lt two H := hH
  have h1_predH : Γ ⊢[PRAAx] le one (pred H) :=
    Order.le_of_lt_succ (lt_congr (.eqRefl one) hH_pos hH2)
  have hpredH_lt : Γ ⊢[PRAAx] lt (pred H) H :=
    le_congr hH_pos (.eqRefl H) (le_refl H)
  refine .orE (zero_or_succ r₀) ?_ ?_
  · let Γ0 := (r₀ ≐ zero) :: Γ
    have hsum : Γ0 ⊢[PRAAx] one + pred H ≐ H :=
      (by ipra_ring : Γ0 ⊢[PRAAx] one + pred H ≐ succ (pred H)).eqTrans hH_pos.eqSymm.wk
    have hrem : Γ0 ⊢[PRAAx] rem (one + pred H) H ≐ r₀ :=
      (congrAp2 remF hsum (.eqRefl H)).eqTrans ((rem_self_zero H hH1.wk).eqTrans Prf.hyp0.eqSymm)
    refine Prf.exI (one : PTm n) ?_
    simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
      PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
      Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
    refine Prf.exI (pred H : PTm n) ?_
    simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
      PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact .andI (le_refl one) (.andI h1H.wk (.andI h1_predH.wk (.andI hpredH_lt.wk hrem)))
  · refine .orE (zero_or_succ (pred r₀)) ?_ ?_
    · let Γ1 := (pred r₀ ≐ zero) :: (r₀ ≐ succ (pred r₀)) :: Γ
      have hr₀_1 : Γ1 ⊢[PRAAx] r₀ ≐ one := Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      have hsum : Γ1 ⊢[PRAAx] two + pred H ≐ H * one + one :=
        (by ipra_ring : Γ1 ⊢[PRAAx] two + pred H ≐ succ (pred H) + one).eqTrans
          ((congrAdd hH_pos.eqSymm.wk.wk (.eqRefl one)).eqTrans (by ipra_ring))
      have hrem : Γ1 ⊢[PRAAx] rem (two + pred H) H ≐ r₀ :=
        (div_mod_unique_at hH_pos.wk.wk hsum h1H.wk.wk).andE₂.eqTrans hr₀_1.eqSymm
      refine Prf.exI (two : PTm n) ?_
      simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
        Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
      refine Prf.exI (pred H : PTm n) ?_
      simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact .andI Common.one_le_two (.andI h2H.wk.wk (.andI h1_predH.wk.wk (.andI hpredH_lt.wk.wk hrem)))
    · let Γ2 := (pred r₀ ≐ succ (pred (pred r₀))) :: (r₀ ≐ succ (pred r₀)) :: Γ
      have h1_pred : Γ2 ⊢[PRAAx] le one (pred r₀) :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
      have hpred_lt_r : Γ2 ⊢[PRAAx] lt (pred r₀) r₀ :=
        le_congr Prf.hyp1 (.eqRefl r₀) (le_refl r₀)
      have hpred_lt_H : Γ2 ⊢[PRAAx] lt (pred r₀) H := lt_of_lt_of_le hpred_lt_r (le_of_lt hr₀.wk.wk)
      have hsum : Γ2 ⊢[PRAAx] one + pred r₀ ≐ r₀ :=
        (by ipra_ring : Γ2 ⊢[PRAAx] one + pred r₀ ≐ succ (pred r₀)).eqTrans Prf.hyp1.eqSymm
      have hrem : Γ2 ⊢[PRAAx] rem (one + pred r₀) H ≐ r₀ :=
        (congrAp2 remF hsum (.eqRefl H)).eqTrans
          (Division.div_mod_of_lt hH_pos.wk.wk hr₀.wk.wk).andE₂
      refine Prf.exI (one : PTm n) ?_
      simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
        Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
      refine Prf.exI (pred r₀ : PTm n) ?_
      simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact .andI (le_refl one) (.andI h1H.wk.wk (.andI h1_pred (.andI hpred_lt_H hrem)))

private theorem linearVecMapModP_at' (φ : PTm 2) (p G I y k : PTm n)
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y) (hk : Γ ⊢[PRAAx] lt k I) :
    Γ ⊢[PRAAx] linearFunctionalModP (coordAfter φ) p G (pairT y k) := by
  have h1 := hlin.allE k
  simp only [Fm.subst_imp, subst_lt, subst_linearFunctionalModP, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h1
  exact h1.impE hk

omit [Coefficients] in
private theorem ram_hord_a_aux (p I a : PTm n) :
    let s := Search.mu ramNzCoordBody I (pairT a p)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))) := by
  intro s
  refine .allI (.impI (.impI ?_))
  ipra_scope i sh Δ1 shifting [p, I, a, s]
  have his : Δ1 ⊢[PRAAx] lt i s' := Prf.hyp1
  have hs_le' : Δ1 ⊢[PRAAx] le s' (Search.mu ramNzCoordBody I' (pairT a' p')) := by
    dsimp only [s', s, sh]
    unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
  have hmin := Search.search_minimal (Γ := Δ1) (f := ramNzCoordBody) (N := I') (i := i)
    (x := pairT a' p') (lt_of_lt_of_le his hs_le')
  exact (ramNzCoordBody_zero_iff a' p' i).2 hmin

omit [Coefficients] in
private theorem ram_hord_L_aux (L_seq p H I u : PTm n)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H) :
    let t := Search.mu ramNzRowBody I (pairT (pairT L_seq p) H)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift (entry L_seq u)) (var 0))) := by
  intro t
  refine .allI (.impI (.impI ?_))
  ipra_scope i sh Δ1 shifting [L_seq, p, H, I, t, u]
  have hit : Δ1 ⊢[PRAAx] lt i t' := Prf.hyp1
  have ht_le' : Δ1 ⊢[PRAAx] le t' (Search.mu ramNzRowBody I' (pairT (pairT L_seq' p') H')) := by
    dsimp only [t', t, sh]
    unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
  have hmin := Search.search_minimal (Γ := Δ1) (f := ramNzRowBody) (N := I') (i := i)
    (x := pairT (pairT L_seq' p') H') (lt_of_lt_of_le hit ht_le')
  have hd := dvd_row_of_ramNzRowBody_ne L_seq' p' H' i u' hmin (shift_le_one hu1).wk.wk
    (shift_lt_fm u H ▸ huH.shift).wk.wk
  rw [show Syn.shift (entry L_seq u) = entry L_seq' u' by
    dsimp only [L_seq', u', sh]; exact shift_entry_tm L_seq u]
  exact hd

/-- Ramified odd-`p` (`p ≥ 3`) quadratic-polar first-visible-coefficient obstruction
(`sections/rh_field.tex` lines 41, 139, 187): over an odd prime `p ≥ 3` and prime `H` with
`p ∤ H` and `H ∤ (p - 1)`, no projected quadratic polar form `2 · a · L_u · L_v` in
`R₀ = 𝔽_p[X]/(X^I)` can match `φ(A₀ · Z^{(u + v) mod H}, y)` once at least one coordinate
`k₀ < I` at some `r₀ < H` survives modulo `p`. -/
theorem ramified_polar_first_visible_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hp3 : Γ ⊢[PRAAx] le three p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G)) (hI : Γ ⊢[PRAAx] le two I)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z H)
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
      (coeffPower p G R S Z r₀)) y) k₀))) :
    Γ ⊢[PRAAx] neg (r0RamifiedPolarEq φ p G R S Z H A₀ I S₁ y a L_seq) := by
  refine .impI ?_
  let Γ0 : List (Fm PTm n) := r0RamifiedPolarEq φ p G R S Z H A₀ I S₁ y a L_seq :: Γ
  have heq : Γ0 ⊢[PRAAx] r0RamifiedPolarEq φ p G R S Z H A₀ I S₁ y a L_seq := Prf.hyp0
  have hp_w : Γ0 ⊢[PRAAx] prime p := hp.wk
  have hp3_w : Γ0 ⊢[PRAAx] le three p := hp3.wk
  have hH_w : Γ0 ⊢[PRAAx] prime H := hH.wk
  have ndpH_w : Γ0 ⊢[PRAAx] neg (dvd p H) := ndpH.wk
  have ndHp_w : Γ0 ⊢[PRAAx] neg (dvd H (pred p)) := ndHp.wk
  have hG_w : Γ0 ⊢[PRAAx] le one G := hG.wk
  have hR_w : Γ0 ⊢[PRAAx] lt R (pw p G) := hR.wk
  have hI_w : Γ0 ⊢[PRAAx] le two I := hI.wk
  have hsep_w : Γ0 ⊢[PRAAx] separatedPowers p G R S Z H := hsep.wk
  have hlin_w : Γ0 ⊢[PRAAx] linearVecMapModP φ p G I y := hlin.wk
  have hr₀_w : Γ0 ⊢[PRAAx] lt r₀ H := hr₀.wk
  have hk₀_w : Γ0 ⊢[PRAAx] lt k₀ I := hk₀.wk
  have hnz_w : Γ0 ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
    (coeffPower p G R S Z r₀)) y) k₀)) := hnz.wk
  have hp2 := hp_w.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  have hH3 := prime_ge_three_of_obstruction p H hp_w hH_w ndpH_w ndHp_w
  have hH2 : Γ0 ⊢[PRAAx] le two H := le_trans (le_succ_self two) hH3
  have hH1 : Γ0 ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hndp2 : Γ0 ⊢[PRAAx] neg (dvd p two) := by
    have hrem2 : Γ0 ⊢[PRAAx] rem two p ≐ two := (Division.div_mod_of_lt hp_pos hp3_w).andE₂
    exact .impI (succ_ne_zero (hrem2.wk.eqSymm.eqTrans Prf.hyp0))
  let s := Search.mu ramNzCoordBody I (pairT a p)
  let t := Search.mu ramNzRowBody I (pairT (pairT L_seq p) H)
  let k := s + two * t
  have hs_spec := Search.search_spec (Γ := Γ0) (f := ramNzCoordBody) I s (pairT a p)
  have ht_spec := Search.search_spec (Γ := Γ0) (f := ramNzRowBody) I t (pairT (pairT L_seq p) H)
  refine .orE (lt_or_le k I) ?_ ?_
  · -- Case 1: `k = s + 2 * t < I` is the leading visible degree of `2 · a · L_u · L_v`.
    let Γlt : List (Fm PTm n) := lt k I :: Γ0
    have hkI0 : Γlt ⊢[PRAAx] lt k I := Prf.hyp0
    have hsI0 : Γlt ⊢[PRAAx] lt s I := lt_of_le_of_lt (le_add_right s (two * t)) hkI0
    have htI0 : Γlt ⊢[PRAAx] lt t I := by
      have ht_le_k : Γlt ⊢[PRAAx] le t k :=
        le_trans (le_congr (.eqRefl t) (by ipra_ring : Γlt ⊢[PRAAx] t + t ≐ two * t) (le_add_right t t))
          (le_add_left (two * t) s)
      exact lt_of_le_of_lt ht_le_k hkI0
    have hnz_as : Γlt ⊢[PRAAx] neg (dvd p (entry a s)) :=
      (ramNzCoordBody_zero_iff a p s).1 (hs_spec.andE₂.andE₁.wk.impE hsI0)
    have hex_u₀ := exists_nz_row_of_ramNzRowBody_zero L_seq p H t hH2.wk
      (ht_spec.andE₂.andE₁.wk.impE htI0)
    refine Prf.exE hex_u₀ ?_
    let u₀ : PTm (n + 1) := var 0
    let bodyU : Fm PTm (n + 1) :=
      le one u₀ ⋏ lt u₀ (Syn.shift H) ⋏
      neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) u₀) (Syn.shift t)))
    let Δ : List (Fm PTm (n + 1)) := bodyU :: Γlt.map Fm.shift
    let wkΔ : ∀ {ψ : Fm PTm n}, (Γlt ⊢[PRAAx] ψ) → (Δ ⊢[PRAAx] ψ.shift) := fun h => h.shift.wk
    let wk0 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Δ ⊢[PRAAx] ψ.shift) :=
      fun h => (h.wk : Γlt ⊢[PRAAx] _).shift.wk
    have hu₀1 : Δ ⊢[PRAAx] le one u₀ := Prf.hyp0.andE₁
    have hu₀H : Δ ⊢[PRAAx] lt u₀ (Syn.shift H) := Prf.hyp0.andE₂.andE₁
    have hnz_u₀ : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) u₀) (Syn.shift t))) :=
      Prf.hyp0.andE₂.andE₂
    have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) := by
      have hs := wk0 hp_w; rwa [shift_prime] at hs
    have hH' : Δ ⊢[PRAAx] prime (Syn.shift H) := by
      have hs := wk0 hH_w; rwa [shift_prime] at hs
    have hp2' := hp'.andE₁
    have hp1' := le_trans Common.one_le_two hp2'
    have hH2' := hH'.andE₁
    have hH1' := le_trans Common.one_le_two hH2'
    have hH_pos' := Common.pos_of_one_le hH1'
    have ndpH' : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (Syn.shift H)) := by
      have hs := wk0 ndpH_w
      have h_sp := hs; simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
        PTm.subst_zero] at h_sp ⊢; exact h_sp
    have ndHp' : Δ ⊢[PRAAx] neg (dvd (Syn.shift H) (pred (Syn.shift p))) := by
      have hs := wk0 ndHp_w
      have h_sp := hs; simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
        PTm.subst_pred, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hndp2' : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) two) := by
      have hs := wk0 hndp2
      have h_sp := hs; simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
        two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hG' : Δ ⊢[PRAAx] le one (Syn.shift G) := (shift_le_one (hG_w.wk : Γlt ⊢[PRAAx] _)).wk
    have hR' : Δ ⊢[PRAAx] lt (Syn.shift R) (pw (Syn.shift p) (Syn.shift G)) := by
      have hs := wk0 hR_w; rwa [shift_lt_fm, shift_pw_tm] at hs
    have hI2' : Δ ⊢[PRAAx] le two (Syn.shift I) := (shift_le_two (hI_w.wk : Γlt ⊢[PRAAx] _)).wk
    have hsep' : Δ ⊢[PRAAx] separatedPowers (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
        (Syn.shift Z) (Syn.shift H) := by
      have hs := wk0 hsep_w; have h_sp := hs; simp only [Fm.shift, subst_separatedPowers] at h_sp ⊢; exact h_sp
    have hkI' : Δ ⊢[PRAAx] lt (Syn.shift k) (Syn.shift I) := by
      have hs := wkΔ hkI0; rwa [shift_lt_fm] at hs
    have hkt' : Δ ⊢[PRAAx] Syn.shift k ≐ Syn.shift s + two * Syn.shift t := by
      dsimp only [k]; simp only [Syn.shift, PTm.subst_add, PTm.subst_mul, two, one,
        PTm.subst_succ, PTm.subst_zero]; exact .eqRefl _
    have hlin_vec' : Δ ⊢[PRAAx] linearVecMapModP φ (Syn.shift p) (Syn.shift G)
        (Syn.shift I) (Syn.shift y) := by
      have hs := wk0 hlin_w; have h_sp := hs; simp only [Fm.shift, subst_linearVecMapModP] at h_sp ⊢; exact h_sp
    have hlin' := linearVecMapModP_at' φ (Syn.shift p) (Syn.shift G) (Syn.shift I)
      (Syn.shift y) (Syn.shift k) hlin_vec' hkI'
    have heq' : Δ ⊢[PRAAx] r0RamifiedPolarEq φ (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
        (Syn.shift Z) (Syn.shift H) (Syn.shift A₀) (Syn.shift I) (Syn.shift S₁)
        (Syn.shift y) (Syn.shift a) (Syn.shift L_seq) := by
      have hs := wk0 heq; have h_sp := hs; simp only [Fm.shift, subst_r0RamifiedPolarEq] at h_sp ⊢; exact h_sp
    have hnz_as' : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (entry (Syn.shift a) (Syn.shift s))) := by
      have hs := wkΔ hnz_as
      have h_sp := hs; simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
        subst_entry, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hord_a' : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
        lt (var 0) (Syn.shift (Syn.shift I)) ⟶
        dvd (Syn.shift (Syn.shift p)) (entry (Syn.shift (Syn.shift a)) (var 0))) := by
      have ha := ram_hord_a_aux (Γ := Δ) (Syn.shift p) (Syn.shift I) (Syn.shift a)
      have hs_eq : Syn.shift s = Search.mu ramNzCoordBody (Syn.shift I) (pairT (Syn.shift a) (Syn.shift p)) := by
        dsimp only [s]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [hs_eq]
    have hord_u₀ : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        lt (var 0) (Syn.shift (Syn.shift I)) ⟶
        dvd (Syn.shift (Syn.shift p)) (entry (Syn.shift (entry (Syn.shift L_seq) u₀)) (var 0))) := by
      have hL := ram_hord_L_aux (Syn.shift L_seq) (Syn.shift p) (Syn.shift H) (Syn.shift I) u₀ hu₀1 hu₀H
      have ht_eq : Syn.shift t = Search.mu ramNzRowBody (Syn.shift I)
          (pairT (pairT (Syn.shift L_seq) (Syn.shift p)) (Syn.shift H)) := by
        dsimp only [t]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [ht_eq]
    -- Step 1a: evaluate at `(u₀, u₀)` to get visible index `r₁ = rem (u₀ + u₀) H`.
    let r₁ := rem (u₀ + u₀) (Syn.shift H)
    have hr₁_lt : Δ ⊢[PRAAx] lt r₁ (Syn.shift H) := (div_mod_at hH_pos').andE₂
    have hnz_r₁ : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (inst2 (coordAfter φ)
        (coeffMul (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift A₀)
          (coeffPower (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift Z) r₁))
        (pairT (Syn.shift y) (Syn.shift k)))) := by
      have hlead := r0_ramified_polar_leading_coord (Syn.shift p) (Syn.shift I) (Syn.shift S₁)
        (Syn.shift a) (entry (Syn.shift L_seq) u₀) (entry (Syn.shift L_seq) u₀)
        (Syn.shift s) (Syn.shift t) hp' hI2' hord_a' hord_u₀ hord_u₀
        (lt_congr hkt' (.eqRefl _) hkI')
      have heq_u₀ := r0_ramified_polar_at φ (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
        (Syn.shift Z) (Syn.shift H) (Syn.shift A₀) (Syn.shift I) (Syn.shift S₁) (Syn.shift y)
        (Syn.shift a) (Syn.shift L_seq) u₀ u₀ heq' hu₀1 hu₀H hu₀1 hu₀H
      have hrem_u₀ := rem_eq_of_scale_two_one (Syn.shift p) (Syn.shift I) _ _ (Syn.shift k)
        hp1' heq_u₀ hkI'
      have hprod_nz : Δ ⊢[PRAAx] neg (dvd (Syn.shift p)
          (two * entry (Syn.shift a) (Syn.shift s) * entry (entry (Syn.shift L_seq) u₀) (Syn.shift t) *
            entry (entry (Syn.shift L_seq) u₀) (Syn.shift t))) := by
        refine .impI ?_
        refine .orE (euclid_lemma_at hp'.wk Prf.hyp0) ?_ (hnz_u₀.wk.wk.impE Prf.hyp0)
        refine .orE (euclid_lemma_at hp'.wk.wk Prf.hyp0) ?_ (hnz_u₀.wk.wk.wk.impE Prf.hyp0)
        exact .orE (euclid_lemma_at hp'.wk.wk.wk Prf.hyp0)
          (hndp2'.wk.wk.wk.wk.impE Prf.hyp0) (hnz_as'.wk.wk.wk.wk.impE Prf.hyp0)
      refine .impI ?_
      refine hprod_nz.wk.impE (hlead.eqSymm.wk.eqTrans
        ((congrAp2 remF (entry_congr (.eqRefl _) hkt'.eqSymm.wk) (.eqRefl _)).eqTrans
          (hrem_u₀.wk.eqTrans ?_)))
      exact (congrAp2 remF (inst2_coordAfter_eq φ _ (Syn.shift y) (Syn.shift k)).eqSymm.wk
        (.eqRefl _)).eqTrans Prf.hyp0
    -- Step 1b: build `outerRowModP` directly for `(bSeq, bSeq)` with scalar `two * entry a s`.
    let bSeq := ramRowSeq (Syn.shift L_seq) (Syn.shift t) (Syn.shift H)
    have hnot := single_row_functional_not_rank_one (coordAfter φ)
      (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (Syn.shift H)
      (Syn.shift A₀) (pairT (Syn.shift y) (Syn.shift k)) r₁
      (two * entry (Syn.shift a) (Syn.shift s)) bSeq bSeq
      hp' hH' ndpH' ndHp' hG' hR' hsep' hlin' hr₁_lt hnz_r₁
    refine hnot.impE (.allI (.impI (.impI ?_)))
    let Δ1 : List (Fm PTm (n + 1 + 1)) :=
      lt (var 0) (Syn.shift (Syn.shift H)) :: le one (var 0) :: Δ.map Fm.shift
    refine .allI (.impI (.impI ?_))
    let sh2 : PTm (n + 1) → PTm (n + 1 + 1 + 1) := fun z => Syn.shift (Syn.shift z)
    let Δ2 : List (Fm PTm (n + 1 + 1 + 1)) :=
      lt (var 0) (sh2 (Syn.shift H)) :: le one (var 0) :: Δ1.map Fm.shift
    let wk2 : ∀ {ψ : Fm PTm (n + 1)}, (Δ ⊢[PRAAx] ψ) → (Δ2 ⊢[PRAAx] ψ.shift.shift) :=
      fun {ψ} h => ((h.shift.wk.wk : Δ1 ⊢[PRAAx] ψ.shift).shift.wk.wk)
    let u : PTm (n + 1 + 1 + 1) := var 1
    let v : PTm (n + 1 + 1 + 1) := var 0
    have hu1 : Δ2 ⊢[PRAAx] le one u := by
      have hs := (Prf.hyp1 : Δ1 ⊢[PRAAx] le one (var 0)).shift
      simp only [Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var] at hs
      exact hs.wk.wk
    have huH : Δ2 ⊢[PRAAx] lt u (sh2 (Syn.shift H)) := by
      have hs := (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift H))).shift
      simp only [Fm.shift, subst_lt, Syn.subst_var] at hs
      exact hs.wk.wk
    have hv1 : Δ2 ⊢[PRAAx] le one v := Prf.hyp1
    have hvH : Δ2 ⊢[PRAAx] lt v (sh2 (Syn.shift H)) := Prf.hyp0
    let p2 := sh2 (Syn.shift p); let G2 := sh2 (Syn.shift G); let R2 := sh2 (Syn.shift R)
    let S2 := sh2 (Syn.shift S); let Z2 := sh2 (Syn.shift Z); let H2 := sh2 (Syn.shift H)
    let A₀2 := sh2 (Syn.shift A₀); let y2 := sh2 (Syn.shift y); let k2 := sh2 (Syn.shift k)
    let a2 := sh2 (Syn.shift a); let L2 := sh2 (Syn.shift L_seq)
    let s2 := sh2 (Syn.shift s); let t2 := sh2 (Syn.shift t)
    let I2 := sh2 (Syn.shift I); let S₁2 := sh2 (Syn.shift S₁)
    have hp_2 : Δ2 ⊢[PRAAx] prime p2 := by
      have hs := wk2 hp'; rwa [shift_prime, shift_prime] at hs
    have hp1_2 : Δ2 ⊢[PRAAx] le one p2 := le_trans Common.one_le_two hp_2.andE₁
    have hI2_2 : Δ2 ⊢[PRAAx] le two I2 := by
      have h_sp := wk2 hI2'; simp only [I2, sh2, Fm.shift, subst_le, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hkI2 : Δ2 ⊢[PRAAx] lt k2 I2 := by
      have hs := wk2 hkI'; rwa [shift_lt_fm, shift_lt_fm] at hs
    have hkt2 : Δ2 ⊢[PRAAx] k2 ≐ s2 + two * t2 := by
      have hs := wk2 hkt'
      have h_sp := hs; simp only [k2, s2, t2, sh2, Syn.shift, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
        two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have heq2 : Δ2 ⊢[PRAAx] r0RamifiedPolarEq φ p2 G2 R2 S2 Z2 H2 A₀2 I2 S₁2 y2 a2 L2 := by
      have hs := wk2 heq'
      have h_sp := hs; simp only [p2, G2, R2, S2, Z2, H2, A₀2, I2, S₁2, y2, a2, L2, sh2, Fm.shift,
        subst_r0RamifiedPolarEq] at h_sp ⊢; exact h_sp
    have hord_a2 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s2) ⟶ lt (var 0) (Syn.shift I2) ⟶
        dvd (Syn.shift p2) (entry (Syn.shift a2) (var 0))) := by
      have ha := ram_hord_a_aux (Γ := Δ2) p2 I2 a2
      have hs_eq : s2 = Search.mu ramNzCoordBody I2 (pairT a2 p2) := by
        dsimp only [s2, I2, a2, p2, sh2, s]
        unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [hs_eq]
    have hord_u2 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t2) ⟶ lt (var 0) (Syn.shift I2) ⟶
        dvd (Syn.shift p2) (entry (Syn.shift (entry L2 u)) (var 0))) := by
      have hL := ram_hord_L_aux L2 p2 H2 I2 u hu1 huH
      have ht_eq : t2 = Search.mu ramNzRowBody I2 (pairT (pairT L2 p2) H2) := by
        dsimp only [t2, I2, L2, p2, H2, sh2, t]
        unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [ht_eq]
    have hord_v2 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t2) ⟶ lt (var 0) (Syn.shift I2) ⟶
        dvd (Syn.shift p2) (entry (Syn.shift (entry L2 v)) (var 0))) := by
      have hL := ram_hord_L_aux L2 p2 H2 I2 v hv1 hvH
      have ht_eq : t2 = Search.mu ramNzRowBody I2 (pairT (pairT L2 p2) H2) := by
        dsimp only [t2, I2, L2, p2, H2, sh2, t]
        unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [ht_eq]
    have hlead := r0_ramified_polar_leading_coord p2 I2 S₁2 a2 (entry L2 u) (entry L2 v) s2 t2
      hp_2 hI2_2 hord_a2 hord_u2 hord_v2 (lt_congr hkt2 (.eqRefl _) hkI2)
    have heq_uv := r0_ramified_polar_at φ p2 G2 R2 S2 Z2 H2 A₀2 I2 S₁2 y2 a2 L2 u v
      heq2 hu1 huH hv1 hvH
    have hrem_eq := rem_eq_of_scale_two_one p2 I2 _ _ k2 hp1_2 heq_uv hkI2
    have hL_coord : Δ2 ⊢[PRAAx] rem (inst2 (coordAfter φ) (coeffMul p2 G2 R2 S2 A₀2
        (coeffPower p2 G2 R2 S2 Z2 (rem (u + v) H2))) (pairT y2 k2)) p2 ≐
        rem (two * entry a2 s2 * entry (entry L2 u) t2 * entry (entry L2 v) t2) p2 :=
      (congrAp2 remF (inst2_coordAfter_eq φ _ y2 k2) (.eqRefl p2)).eqTrans
        (hrem_eq.eqSymm.eqTrans
          ((congrAp2 remF (entry_congr (.eqRefl _) hkt2) (.eqRefl p2)).eqTrans hlead))
    have hbu := ram_row_seq_at L2 t2 H2 u huH
    have hbv := ram_row_seq_at L2 t2 H2 v hvH
    have hR_prod : Δ2 ⊢[PRAAx]
        rem (two * entry a2 s2 * entry (entry L2 u) t2 * entry (entry L2 v) t2) p2 ≐
        rem ((two * entry a2 s2) * entry (ramRowSeq L2 t2 H2) u * entry (ramRowSeq L2 t2 H2) v) p2 :=
      congrAp2 remF (congrMul (congrMul (.eqRefl _) hbu.eqSymm) hbv.eqSymm) (.eqRefl p2)
    have hfin := hL_coord.eqTrans hR_prod
    have h_sp := hfin; simp only [bSeq, p2, G2, R2, S2, Z2, H2, A₀2, y2, k2, a2, L2, s2, t2, u, v, sh2,
      Syn.shift, subst_ramRowSeq, subst_pairT, subst_entry, PTm.subst_mul, two, one,
      PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  · -- Case 2: `I ≤ k = s + 2 * t`, so every `k₀ < I` lies strictly below `s + 2 * t`.
    let Γle : List (Fm PTm n) := le I k :: Γ0
    have hk₀_k : Γle ⊢[PRAAx] lt k₀ k := lt_of_lt_of_le hk₀_w.wk Prf.hyp0
    have hex_pair := ram_exists_nonzero_pair_sum_mod H r₀ (hH3.wk : Γle ⊢[PRAAx] _) (hr₀_w.wk : Γle ⊢[PRAAx] _)
    refine Prf.exE hex_pair ?_
    let exF : Fm PTm (n + 1) := Fm.ex (le one (var 1) ⋏ lt (var 1) (Syn.shift (Syn.shift H)) ⋏
      le one (var 0) ⋏ lt (var 0) (Syn.shift (Syn.shift H)) ⋏
      rem (var 1 + var 0) (Syn.shift (Syn.shift H)) ≐ Syn.shift (Syn.shift r₀))
    refine Prf.exE (Prf.hyp0 : (exF :: Γle.map Fm.shift) ⊢[PRAAx] exF) ?_
    let sh2 : PTm n → PTm (n + 1 + 1) := fun z => Syn.shift (Syn.shift z)
    let bodyF : Fm PTm (n + 1 + 1) := le one (var 1) ⋏ lt (var 1) (sh2 H) ⋏
      le one (var 0) ⋏ lt (var 0) (sh2 H) ⋏ rem (var 1 + var 0) (sh2 H) ≐ sh2 r₀
    let Δp : List (Fm PTm (n + 1 + 1)) := bodyF :: (exF :: Γle.map Fm.shift).map Fm.shift
    let wk2 : ∀ {ψ : Fm PTm n}, (Γle ⊢[PRAAx] ψ) → (Δp ⊢[PRAAx] ψ.shift.shift) :=
      fun {ψ} h => ((h.shift.wk : (exF :: Γle.map Fm.shift) ⊢[PRAAx] ψ.shift).shift.wk)
    let wk2_0 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Δp ⊢[PRAAx] ψ.shift.shift) :=
      fun h => wk2 (h.wk : Γle ⊢[PRAAx] _)
    let u : PTm (n + 1 + 1) := var 1
    let v : PTm (n + 1 + 1) := var 0
    have hu1 : Δp ⊢[PRAAx] le one u := Prf.hyp0.andE₁
    have huH : Δp ⊢[PRAAx] lt u (sh2 H) := Prf.hyp0.andE₂.andE₁
    have hv1 : Δp ⊢[PRAAx] le one v := Prf.hyp0.andE₂.andE₂.andE₁
    have hvH : Δp ⊢[PRAAx] lt v (sh2 H) := Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    have huv_r₀ : Δp ⊢[PRAAx] rem (u + v) (sh2 H) ≐ sh2 r₀ := Prf.hyp0.andE₂.andE₂.andE₂.andE₂
    have hp2_2 : Δp ⊢[PRAAx] le two (sh2 p) := by
      have h_sp := wk2_0 hp2; simp only [sh2, Fm.shift, subst_le, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hp1_2 : Δp ⊢[PRAAx] le one (sh2 p) := le_trans Common.one_le_two hp2_2
    have hI2_2 : Δp ⊢[PRAAx] le two (sh2 I) := by
      have h_sp := wk2_0 hI_w; simp only [sh2, Fm.shift, subst_le, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have heq2 : Δp ⊢[PRAAx] r0RamifiedPolarEq φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 H)
        (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) := by
      have hs := wk2_0 heq
      have h_sp := hs; simp only [sh2, Fm.shift, subst_r0RamifiedPolarEq] at h_sp ⊢; exact h_sp
    have hk₀_2 : Δp ⊢[PRAAx] lt (sh2 k₀) (sh2 I) := by
      have hs := wk2_0 hk₀_w; rwa [shift_lt_fm, shift_lt_fm] at hs
    have hjk_2 : Δp ⊢[PRAAx] lt (sh2 k₀) (sh2 s + two * sh2 t) := by
      have hs := wk2 hk₀_k
      have h_sp := hs; simp only [k, sh2, Syn.shift, Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, two, one,
        PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hnz2 : Δp ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S)
        (sh2 A₀) (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 r₀))) (sh2 y)) (sh2 k₀))) := by
      have hs := wk2_0 hnz_w
      have h_sp := hs; simp only [neg, dvd, sh2, Syn.shift, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
        subst_ap2, subst_entry, subst_inst2, subst_coeffMul, subst_coeffPower, PTm.subst_zero] at h_sp ⊢; exact h_sp
    have hord_a2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 s)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
        dvd (Syn.shift (sh2 p)) (entry (Syn.shift (sh2 a)) (var 0))) := by
      have ha := ram_hord_a_aux (Γ := Δp) (sh2 p) (sh2 I) (sh2 a)
      have hs_eq : sh2 s = Search.mu ramNzCoordBody (sh2 I) (pairT (sh2 a) (sh2 p)) := by
        dsimp only [sh2, s]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [hs_eq]
    have hord_u2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 t)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
        dvd (Syn.shift (sh2 p)) (entry (Syn.shift (entry (sh2 L_seq) u)) (var 0))) := by
      have hL := ram_hord_L_aux (sh2 L_seq) (sh2 p) (sh2 H) (sh2 I) u hu1 huH
      have ht_eq : sh2 t = Search.mu ramNzRowBody (sh2 I) (pairT (pairT (sh2 L_seq) (sh2 p)) (sh2 H)) := by
        dsimp only [sh2, t]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [ht_eq]
    have hord_v2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 t)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
        dvd (Syn.shift (sh2 p)) (entry (Syn.shift (entry (sh2 L_seq) v)) (var 0))) := by
      have hL := ram_hord_L_aux (sh2 L_seq) (sh2 p) (sh2 H) (sh2 I) v hv1 hvH
      have ht_eq : sh2 t = Search.mu ramNzRowBody (sh2 I) (pairT (pairT (sh2 L_seq) (sh2 p)) (sh2 H)) := by
        dsimp only [sh2, t]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
      rwa [ht_eq]
    have hM0 := r0_ramified_polar_below_zero (sh2 p) (sh2 I) (sh2 S₁) (sh2 a)
      (entry (sh2 L_seq) u) (entry (sh2 L_seq) v) (sh2 s) (sh2 t) (sh2 k₀)
      hp2_2 hI2_2 hord_a2' hord_u2' hord_v2' hk₀_2 hjk_2
    have heq_uv := r0_ramified_polar_at φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 H)
      (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) u v heq2 hu1 huH hv1 hvH
    have heq_rem := rem_eq_of_scale_two_one (sh2 p) (sh2 I) _ _ (sh2 k₀) hp1_2 heq_uv hk₀_2
    have hpow_r : Δp ⊢[PRAAx] coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (rem (u + v) (sh2 H)) ≐
        coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 r₀) :=
      coeff_power_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 Z)) huv_r₀
    have hN_eq : Δp ⊢[PRAAx] entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 r₀))) (sh2 y)) (sh2 k₀) ≐
        entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
          (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (rem (u + v) (sh2 H)))) (sh2 y)) (sh2 k₀) :=
      entry_congr (congrInst2 φ (mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 A₀))
        hpow_r.eqSymm) (.eqRefl (sh2 y))) (.eqRefl (sh2 k₀))
    exact hnz2.impE (((congrAp2 remF hN_eq (.eqRefl (sh2 p))).eqTrans heq_rem.eqSymm).eqTrans hM0)

/-- Prefix-truncation specialization of `ramified_polar_first_visible_obstruction`. -/
theorem ramified_polar_prefix_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p G R S Z H A₀ I S₁ a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hp3 : Γ ⊢[PRAAx] le three p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hI : Γ ⊢[PRAAx] le two I) (hIG : Γ ⊢[PRAAx] le I G)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z H)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) (pairT p I)) k₀))) :
    Γ ⊢[PRAAx] neg (r0RamifiedPolarEq prefixMapBody p G R S Z H A₀ I S₁ (pairT p I) a L_seq) :=
  ramified_polar_first_visible_obstruction prefixMapBody p G R S Z H A₀ I S₁ (pairT p I) a L_seq
    r₀ k₀ hp hp3 hH ndpH ndHp hG hR hI hsep
    (prefix_linear_vec_map p G I (le_trans Common.one_le_two hp.andE₁) hIG) hr₀ hk₀ hnz

/-- Equality in `R₀ = 𝔽_p[X]/(X^I)` between the ramified quadratic polar form
`2 · a · L_u · L_v` and `φ(A₀ · Z^{(u + v) mod Hc}, y)` asserted **strictly on true unit labels**
`gcd u Hc ≐ one`, `gcd v Hc ≐ one`. -/
def r0UnitRamifiedPolarEq (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift Hc) ⟶
    gcd (var 0) (Syn.shift Hc) ≐ one ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift Hc)) ⟶
      gcd (var 0) (Syn.shift (Syn.shift Hc)) ≐ one ⟶
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) two
        (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
          (Syn.shift (Syn.shift a))
          (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
            (entry (Syn.shift (Syn.shift L_seq)) (var 1))
            (entry (Syn.shift (Syn.shift L_seq)) (var 0)))) ≐
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (inst2 φ (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift A₀))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
              (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Z))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift Hc)))))
          (Syn.shift (Syn.shift y)))))
private theorem subst_r0UnitRamifiedPolarEq {m k : ℕ} (σ : Fin m → PTm k)
    (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq : PTm m) :
    (r0UnitRamifiedPolarEq φ p G R S Z Hc A₀ I S₁ y a L_seq).subst σ =
      r0UnitRamifiedPolarEq φ (Syn.subst σ p) (Syn.subst σ G) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ Z) (Syn.subst σ Hc) (Syn.subst σ A₀) (Syn.subst σ I) (Syn.subst σ S₁)
        (Syn.subst σ y) (Syn.subst σ a) (Syn.subst σ L_seq) := by
  simp only [r0UnitRamifiedPolarEq, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_coeffScale, subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2,
    subst_gcd, two, one, PTm.subst_add, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.shift_var, fin1_eq, up_zero, up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem r0_unit_ramified_polar_at
    (φ : PTm 2) (p G R S Z Hc A₀ I S₁ y a L_seq u v : PTm n)
    (heq : Γ ⊢[PRAAx] r0UnitRamifiedPolarEq φ p G R S Z Hc A₀ I S₁ y a L_seq)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u Hc) (hug : Γ ⊢[PRAAx] gcd u Hc ≐ one)
    (hv1 : Γ ⊢[PRAAx] le one v) (hvH : Γ ⊢[PRAAx] lt v Hc) (hvg : Γ ⊢[PRAAx] gcd v Hc ≐ one) :
    Γ ⊢[PRAAx] coeffScale p I two (coeffMul p I zero S₁ a
        (coeffMul p I zero S₁ (entry L_seq u) (entry L_seq v))) ≐
      coeffScale p I one (inst2 φ (coeffMul p G R S A₀
        (coeffPower p G R S Z (rem (u + v) Hc))) y) := by
  unfold r0UnitRamifiedPolarEq at heq
  have h1 := heq.allE u
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale,
    subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2, subst_gcd,
    two, one, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq,
    up_zero, up_succ, Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := (((h1.impE hu1).impE huH).impE hug).allE v
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale, subst_coeffMul,
    subst_coeffPower, subst_entry, subst_inst2, subst_ap2, subst_gcd,
    PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h2
  exact ((h2.impE hv1).impE hvH).impE hvg

/-- Joint composite-modulus AND ramified odd-`p` quadratic-polar obstruction **strictly on unit
labels** (`gcd u (M * H) ≐ one`, `gcd v (M * H) ≐ one`): combines both extensions of Theorem
`fr:thm:obstruct` (`sections/rh_field.tex` lines 41, 187). -/
theorem ramified_composite_unit_label_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z M H A₀ I S₁ y a L_seq u₀ v₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hp3 : Γ ⊢[PRAAx] le three p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hM : Γ ⊢[PRAAx] le one M) (ndHM : Γ ⊢[PRAAx] neg (dvd H M))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G)) (hI : Γ ⊢[PRAAx] le two I)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z (M * H))
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y)
    (hu₀1 : Γ ⊢[PRAAx] le one u₀) (hu₀g : Γ ⊢[PRAAx] gcd u₀ (M * H) ≐ one)
    (huvM : Γ ⊢[PRAAx] rem u₀ M ≐ rem v₀ M)
    (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
      (coeffPower p G R S Z (rem (u₀ + v₀) (M * H)))) y) k₀))) :
    Γ ⊢[PRAAx] neg (r0UnitRamifiedPolarEq φ p G R S Z (M * H) A₀ I S₁ y a L_seq) := by
  refine .impI ?_
  let Γ0 : List (Fm PTm n) := r0UnitRamifiedPolarEq φ p G R S Z (M * H) A₀ I S₁ y a L_seq :: Γ
  have hp_0 : Γ0 ⊢[PRAAx] prime p := hp.wk
  have hp3_0 : Γ0 ⊢[PRAAx] le three p := hp3.wk
  have hH_0 : Γ0 ⊢[PRAAx] prime H := hH.wk
  have ndpH_0 : Γ0 ⊢[PRAAx] neg (dvd p H) := ndpH.wk
  have ndHp_0 : Γ0 ⊢[PRAAx] neg (dvd H (pred p)) := ndHp.wk
  have hM_0 : Γ0 ⊢[PRAAx] le one M := hM.wk
  have ndHM_0 : Γ0 ⊢[PRAAx] neg (dvd H M) := ndHM.wk
  have hG_0 : Γ0 ⊢[PRAAx] le one G := hG.wk
  have hR_0 : Γ0 ⊢[PRAAx] lt R (pw p G) := hR.wk
  have hI_0 : Γ0 ⊢[PRAAx] le two I := hI.wk
  have hsep_0 : Γ0 ⊢[PRAAx] separatedPowers p G R S Z (M * H) := hsep.wk
  have hlin_0 : Γ0 ⊢[PRAAx] linearVecMapModP φ p G I y := hlin.wk
  have hu₀1_0 : Γ0 ⊢[PRAAx] le one u₀ := hu₀1.wk
  have hu₀g_0 : Γ0 ⊢[PRAAx] gcd u₀ (M * H) ≐ one := hu₀g.wk
  have huvM_0 : Γ0 ⊢[PRAAx] rem u₀ M ≐ rem v₀ M := huvM.wk
  have hk₀_0 : Γ0 ⊢[PRAAx] lt k₀ I := hk₀.wk
  have hnz_0 : Γ0 ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀
    (coeffPower p G R S Z (rem (u₀ + v₀) (M * H)))) y) k₀)) := hnz.wk
  have hH_pos0 := Common.pos_of_one_le (le_trans Common.one_le_two hH_0.andE₁)
  have hM_pos0 := Common.pos_of_one_le hM_0
  have hgcdHM0 : Γ0 ⊢[PRAAx] gcd H M ≐ one := gcd_prime hH_0 ndHM_0
  have hc_eM : Γ0 ⊢[PRAAx] rem zero (gcd H M) ≐ rem one (gcd H M) :=
    (congrAp2 remF (.eqRefl zero) hgcdHM0).eqTrans
      ((rem_one_zero zero).eqTrans ((rem_one_zero one).eqSymm.eqTrans
        (congrAp2 remF (.eqRefl one) hgcdHM0.eqSymm)))
  refine Prf.exE (crt_exists_at (A := H) (B := M) (r := zero) (s := one) hH_pos0 hM_pos0 hc_eM) ?_
  let fm_eM : Fm PTm (n + 1) :=
    rem (var 0) (Syn.shift H) ≐ rem (Syn.shift (zero : PTm n)) (Syn.shift H) ⋏
    rem (var 0) (Syn.shift M) ≐ rem (Syn.shift (one : PTm n)) (Syn.shift M)
  let Γ1 : List (Fm PTm (n + 1)) := fm_eM :: Γ0.map Fm.shift
  have hH_1 : Γ1 ⊢[PRAAx] prime (Syn.shift H) := (shift_prime H ▸ hH_0.shift).wk
  have hH_pos1 := Common.pos_of_one_le (le_trans Common.one_le_two hH_1.andE₁)
  have hM_1 : Γ1 ⊢[PRAAx] le one (Syn.shift M) := (shift_le_one hM_0).wk
  have hM_pos1 := Common.pos_of_one_le hM_1
  have hgcdHM1 : Γ1 ⊢[PRAAx] gcd (Syn.shift H) (Syn.shift M) ≐ one :=
    gcd_prime hH_1
      (by
        have hs := ndHM_0.shift
        simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
          PTm.subst_zero] at hs
        exact hs.wk)
  have hc_eH : Γ1 ⊢[PRAAx] rem one (gcd (Syn.shift H) (Syn.shift M)) ≐
      rem zero (gcd (Syn.shift H) (Syn.shift M)) :=
    (congrAp2 remF (.eqRefl one) hgcdHM1).eqTrans
      ((rem_one_zero one).eqTrans ((rem_one_zero zero).eqSymm.eqTrans
        (congrAp2 remF (.eqRefl zero) hgcdHM1.eqSymm)))
  refine Prf.exE (crt_exists_at (A := Syn.shift H) (B := Syn.shift M) (r := one) (s := zero)
    hH_pos1 hM_pos1 hc_eH) ?_
  let fm_eH : Fm PTm (n + 1 + 1) :=
    rem (var 0) (Syn.shift (Syn.shift H)) ≐ rem (Syn.shift (one : PTm (n + 1))) (Syn.shift (Syn.shift H)) ⋏
    rem (var 0) (Syn.shift (Syn.shift M)) ≐ rem (Syn.shift (zero : PTm (n + 1))) (Syn.shift (Syn.shift M))
  let sh2 : PTm n → PTm (n + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Γ2 : List (Fm PTm (n + 1 + 1)) := fm_eH :: Γ1.map Fm.shift
  let wk2 : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Γ2 ⊢[PRAAx] ψ.shift.shift) :=
    fun {ψ} h => ((h.shift.wk : Γ1 ⊢[PRAAx] ψ.shift).shift.wk)
  let eM : PTm (n + 1 + 1) := var 1
  let eH : PTm (n + 1 + 1) := var 0
  have hp_2 : Γ2 ⊢[PRAAx] prime (sh2 p) := by
    have hs := wk2 hp_0; rwa [shift_prime, shift_prime] at hs
  have hp3_2 : Γ2 ⊢[PRAAx] le three (sh2 p) := by
    have h_sp := wk2 hp3_0; simp only [sh2, Fm.shift, subst_le, three, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hH_2 : Γ2 ⊢[PRAAx] prime (sh2 H) := by
    have hs := wk2 hH_0; rwa [shift_prime, shift_prime] at hs
  have hp2_2 := hp_2.andE₁
  have hH2_2 := hH_2.andE₁
  have hH1_2 := le_trans Common.one_le_two hH2_2
  have hH_pos2 := Common.pos_of_one_le hH1_2
  have ndpH_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (sh2 H)) := by
    have hs := wk2 ndpH_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have ndHp_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) (pred (sh2 p))) := by
    have hs := wk2 ndHp_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_pred, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hM_2 : Γ2 ⊢[PRAAx] le one (sh2 M) := by
    have h_sp := wk2 hM_0; simp only [sh2, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hM_pos2 := Common.pos_of_one_le hM_2
  have ndHM_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) (sh2 M)) := by
    have hs := wk2 ndHM_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hG_2 : Γ2 ⊢[PRAAx] le one (sh2 G) := by
    have h_sp := wk2 hG_0; simp only [sh2, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hR_2 : Γ2 ⊢[PRAAx] lt (sh2 R) (pw (sh2 p) (sh2 G)) := by
    have hs := wk2 hR_0; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hI_2 : Γ2 ⊢[PRAAx] le two (sh2 I) := by
    have h_sp := wk2 hI_0; simp only [sh2, Fm.shift, subst_le, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hsep_2 : Γ2 ⊢[PRAAx] separatedPowers (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 M * sh2 H) := by
    have hs := wk2 hsep_0
    have h_sp := hs; simp only [sh2, Fm.shift, subst_separatedPowers, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have hlin_2 : Γ2 ⊢[PRAAx] linearVecMapModP φ (sh2 p) (sh2 G) (sh2 I) (sh2 y) := by
    have hs := wk2 hlin_0; have h_sp := hs; simp only [sh2, Fm.shift, subst_linearVecMapModP] at h_sp ⊢; exact h_sp
  have hu₀1_2 : Γ2 ⊢[PRAAx] le one (sh2 u₀) := by
    have h_sp := wk2 hu₀1_0; simp only [sh2, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hu₀g_2 : Γ2 ⊢[PRAAx] gcd (sh2 u₀) (sh2 M * sh2 H) ≐ one := by
    have hs := wk2 hu₀g_0
    have h_sp := hs; simp only [sh2, Fm.shift, Fm.subst_eq, subst_gcd, PTm.subst_mul, one,
      PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have huvM_2 : Γ2 ⊢[PRAAx] rem (sh2 u₀) (sh2 M) ≐ rem (sh2 v₀) (sh2 M) := by
    have hs := wk2 huvM_0; have h_sp := hs; simp only [sh2, Fm.shift, Fm.subst_eq, subst_ap2] at h_sp ⊢; exact h_sp
  have hk₀_2 : Γ2 ⊢[PRAAx] lt (sh2 k₀) (sh2 I) := by
    have hs := wk2 hk₀_0; rwa [shift_lt_fm, shift_lt_fm] at hs
  have hnz_2 : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S)
      (sh2 A₀) (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
        (rem (sh2 u₀ + sh2 v₀) (sh2 M * sh2 H)))) (sh2 y)) (sh2 k₀))) := by
    have hs := wk2 hnz_0
    have h_sp := hs; simp only [sh2, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
      subst_entry, subst_inst2, subst_coeffMul, subst_coeffPower, PTm.subst_add, PTm.subst_mul,
      PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heq_2 : Γ2 ⊢[PRAAx] r0UnitRamifiedPolarEq φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
      (sh2 M * sh2 H) (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) := by
    have hs := wk2 (Prf.hyp0 : Γ0 ⊢[PRAAx] _)
    have h_sp := hs; simp only [sh2, Fm.shift, subst_r0UnitRamifiedPolarEq, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heM_raw : Γ2 ⊢[PRAAx] fm_eM.shift := (Prf.hyp0 : Γ1 ⊢[PRAAx] fm_eM).shift.wk
  have heM_H : Γ2 ⊢[PRAAx] rem eM (sh2 H) ≐ zero := by
    have h1 := heM_raw.andE₁
    simp only [Syn.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero, Syn.subst_var] at h1
    exact h1.eqTrans (rem_zero (sh2 H))
  have heM_M : Γ2 ⊢[PRAAx] rem eM (sh2 M) ≐ rem one (sh2 M) := by
    have h1 := heM_raw.andE₂
    simp only [Syn.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var] at h1
    exact h1
  have heH_raw : Γ2 ⊢[PRAAx] fm_eH := Prf.hyp0
  have heH_H : Γ2 ⊢[PRAAx] rem eH (sh2 H) ≐ one := by
    have h1 := heH_raw.andE₁
    simp only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero] at h1
    exact h1.eqTrans (Division.div_mod_of_lt hH_pos2 hH2_2).andE₂
  have heH_M : Γ2 ⊢[PRAAx] rem eH (sh2 M) ≐ zero := by
    have h1 := heH_raw.andE₂
    simp only [Syn.shift, PTm.subst_zero] at h1
    exact h1.eqTrans (rem_zero (sh2 M))
  have heH_ndH : Γ2 ⊢[PRAAx] neg (dvd (sh2 H) eH) :=
    .impI (succ_ne_zero (heH_H.wk.eqSymm.eqTrans Prf.hyp0))
  let ZH := coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) eH
  have hsep_ZH := separated_powers_of_crt_exponent (sh2 p) (sh2 G) (sh2 R) (sh2 S)
    (sh2 Z) (sh2 M) (sh2 H) eH hp2_2 hG_2 hR_2 hM_2 hH_2 heH_M heH_ndH hsep_2
  let c := rem (sh2 u₀) (sh2 M)
  let shiftExp := two * (c * eM)
  let A₀' := coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
    (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) shiftExp)
  let r₀ := rem (sh2 u₀ + sh2 v₀) (sh2 H)
  have hr₀_lt : Γ2 ⊢[PRAAx] lt r₀ (sh2 H) := (div_mod_at hH_pos2).andE₂
  have hrem_r₀_MH : Γ2 ⊢[PRAAx] rem (shiftExp + eH * r₀) (sh2 M * sh2 H) ≐
      rem (sh2 u₀ + sh2 v₀) (sh2 M * sh2 H) := by
    refine crt_unique_coprime hM_2 hH_2 ndHM_2 ?_ ?_
    · have hceM : Γ2 ⊢[PRAAx] rem (c * eM) (sh2 M) ≐ rem (sh2 u₀) (sh2 M) :=
        (rem_mul_congr_both hM_pos2 (rem_idem hM_2) heM_M).eqTrans
          (congrAp2 remF (Common.mul_one_right (sh2 u₀)) (.eqRefl (sh2 M)))
      have hshM : Γ2 ⊢[PRAAx] rem shiftExp (sh2 M) ≐ rem (two * sh2 u₀) (sh2 M) :=
        rem_mul_congr_both hM_pos2 (.eqRefl _) hceM
      have heHr : Γ2 ⊢[PRAAx] rem (eH * r₀) (sh2 M) ≐ rem zero (sh2 M) :=
        (rem_mul_congr_both hM_pos2 (heH_M.eqTrans (rem_zero (sh2 M)).eqSymm) (.eqRefl _)).eqTrans
          (congrAp2 remF (zero_mul r₀) (.eqRefl (sh2 M)))
      have hL := (rem_add_congr hM_pos2 hshM heHr).eqTrans (congrAp2 remF (add_zero _) (.eqRefl (sh2 M)))
      have hR : Γ2 ⊢[PRAAx] rem (sh2 u₀ + sh2 v₀) (sh2 M) ≐ rem (two * sh2 u₀) (sh2 M) :=
        (rem_add_congr hM_pos2 (.eqRefl _) huvM_2.eqSymm).eqTrans
          (congrAp2 remF (by ipra_ring : Γ2 ⊢[PRAAx] sh2 u₀ + sh2 u₀ ≐ two * sh2 u₀) (.eqRefl (sh2 M)))
      exact hL.eqTrans hR.eqSymm
    · have hceH : Γ2 ⊢[PRAAx] rem (c * eM) (sh2 H) ≐ rem zero (sh2 H) :=
        (rem_mul_congr_both hH_pos2 (.eqRefl _) (heM_H.eqTrans (rem_zero (sh2 H)).eqSymm)).eqTrans
          (congrAp2 remF (mul_zero c) (.eqRefl (sh2 H)))
      have hshH : Γ2 ⊢[PRAAx] rem shiftExp (sh2 H) ≐ rem zero (sh2 H) :=
        (rem_mul_congr_both hH_pos2 (.eqRefl _) hceH).eqTrans
          (congrAp2 remF (mul_zero _) (.eqRefl (sh2 H)))
      have heHr : Γ2 ⊢[PRAAx] rem (eH * r₀) (sh2 H) ≐ rem (sh2 u₀ + sh2 v₀) (sh2 H) :=
        (rem_mul_congr_both hH_pos2
          (heH_H.eqTrans (Division.div_mod_of_lt hH_pos2 hH2_2).andE₂.eqSymm)
          (rem_idem hH1_2)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl (sh2 H)))
      exact (rem_add_congr hH_pos2 hshH heHr).eqTrans
        (congrAp2 remF (zero_add _) (.eqRefl (sh2 H)))
  have hA₀'_r₀ : Γ2 ⊢[PRAAx] coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) A₀'
      (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH r₀) ≐
      coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀)
        (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z)
          (rem (sh2 u₀ + sh2 v₀) (sh2 M * sh2 H))) :=
    (coeff_mul_assoc (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 A₀) _ _ hp2_2 hG_2 hR_2).eqTrans
      (mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 A₀))
        ((mul_pair_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl _)
          (coeff_power_mul (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) eH r₀ hp2_2 hG_2 hR_2).eqSymm).eqTrans
          ((coeff_power_add (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) shiftExp (eH * r₀)
            hp2_2 hG_2 hR_2).eqSymm.eqTrans
            ((root_power_rem (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 M * sh2 H) _
              hsep_2.andE₁).eqTrans
              (coeff_power_congr (sh2 p) (sh2 G) (sh2 R) (sh2 S) (.eqRefl (sh2 Z)) hrem_r₀_MH)))))
  have hnz_A₀' : Γ2 ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G)
      (sh2 R) (sh2 S) A₀' (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) ZH r₀)) (sh2 y)) (sh2 k₀))) := by
    refine .impI ?_
    have he := congrAp2 remF (entry_congr (congrInst2 φ hA₀'_r₀ (.eqRefl (sh2 y)))
      (.eqRefl (sh2 k₀))) (.eqRefl (sh2 p))
    exact hnz_2.wk.impE (he.wk.eqSymm.eqTrans Prf.hyp0)
  let L_unit := crtUnitSeq (sh2 L_seq) (c * eM) eH (sh2 M * sh2 H) (sh2 H)
  have hnot := ramified_polar_first_visible_obstruction φ (sh2 p) (sh2 G) (sh2 R) (sh2 S)
    ZH (sh2 H) A₀' (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) L_unit r₀ (sh2 k₀)
    hp_2 hp3_2 hH_2 ndpH_2 ndHp_2 hG_2 hR_2 hI_2 hsep_ZH hlin_2 hr₀_lt hk₀_2 hnz_A₀'
  refine hnot.impE (.allI (.impI (.impI ?_)))
  let Γ3 : List (Fm PTm (n + 1 + 1 + 1)) :=
    lt (var 0) (Syn.shift (sh2 H)) :: le one (var 0) :: Γ2.map Fm.shift
  refine .allI (.impI (.impI ?_))
  let sh4 : PTm (n + 1 + 1) → PTm (n + 1 + 1 + 1 + 1) := fun z => Syn.shift (Syn.shift z)
  let Γ4 : List (Fm PTm (n + 1 + 1 + 1 + 1)) :=
    lt (var 0) (sh4 (sh2 H)) :: le one (var 0) :: Γ3.map Fm.shift
  let wk4 : ∀ {ψ : Fm PTm (n + 1 + 1)}, (Γ2 ⊢[PRAAx] ψ) → (Γ4 ⊢[PRAAx] ψ.shift.shift) :=
    fun {ψ} h => ((h.shift.wk.wk : Γ3 ⊢[PRAAx] ψ.shift).shift.wk.wk)
  let x : PTm (n + 1 + 1 + 1 + 1) := var 1
  let v : PTm (n + 1 + 1 + 1 + 1) := var 0
  have hx1 : Γ4 ⊢[PRAAx] le one x := by
    have hs := (Prf.hyp1 : Γ3 ⊢[PRAAx] le one (var 0)).shift
    simp only [Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero, Syn.subst_var] at hs
    exact hs.wk.wk
  have hxH : Γ4 ⊢[PRAAx] lt x (sh4 (sh2 H)) := by
    have hs := (Prf.hyp0 : Γ3 ⊢[PRAAx] lt (var 0) (Syn.shift (sh2 H))).shift
    simp only [Fm.shift, subst_lt, Syn.subst_var] at hs
    exact hs.wk.wk
  have hv1 : Γ4 ⊢[PRAAx] le one v := Prf.hyp1
  have hvH : Γ4 ⊢[PRAAx] lt v (sh4 (sh2 H)) := Prf.hyp0
  let p4 := sh4 (sh2 p); let G4 := sh4 (sh2 G); let R4 := sh4 (sh2 R); let S4 := sh4 (sh2 S)
  let Z4 := sh4 (sh2 Z); let M4 := sh4 (sh2 M); let H4 := sh4 (sh2 H); let A₀4 := sh4 (sh2 A₀)
  let I4 := sh4 (sh2 I); let S₁4 := sh4 (sh2 S₁); let y4 := sh4 (sh2 y); let a4 := sh4 (sh2 a)
  let L4 := sh4 (sh2 L_seq); let u₀4 := sh4 (sh2 u₀)
  let eM4 := sh4 eM; let eH4 := sh4 eH; let c4 := rem u₀4 M4
  have hp2_4 : Γ4 ⊢[PRAAx] le two p4 := by
    have h_sp := wk4 hp2_2; simp only [p4, sh4, Fm.shift, subst_le, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hH_4 : Γ4 ⊢[PRAAx] prime H4 := by
    have hs := wk4 hH_2; rwa [shift_prime, shift_prime] at hs
  have hH2_4 := hH_4.andE₁
  have hH1_4 := le_trans Common.one_le_two hH2_4
  have hH_pos4 := Common.pos_of_one_le hH1_4
  have hM_4 : Γ4 ⊢[PRAAx] le one M4 := by
    have h_sp := wk4 hM_2; simp only [M4, sh4, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hM_pos4 := Common.pos_of_one_le hM_4
  have ndHM_4 : Γ4 ⊢[PRAAx] neg (dvd H4 M4) := by
    have hs := wk4 ndHM_2
    have h_sp := hs; simp only [H4, M4, sh4, neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq,
      subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hG_4 : Γ4 ⊢[PRAAx] le one G4 := by
    have h_sp := wk4 hG_2; simp only [G4, sh4, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hR_4 : Γ4 ⊢[PRAAx] lt R4 (pw p4 G4) := by
    have hs := wk4 hR_2; rwa [shift_lt_fm, shift_lt_fm, shift_pw_tm, shift_pw_tm] at hs
  have hu₀1_4 : Γ4 ⊢[PRAAx] le one u₀4 := by
    have h_sp := wk4 hu₀1_2; simp only [u₀4, sh4, Fm.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hu₀g_4 : Γ4 ⊢[PRAAx] gcd u₀4 (M4 * H4) ≐ one := by
    have hs := wk4 hu₀g_2
    have h_sp := hs; simp only [u₀4, M4, H4, sh4, Fm.shift, Fm.subst_eq, subst_gcd, PTm.subst_mul, one,
      PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hsep_4 : Γ4 ⊢[PRAAx] separatedPowers p4 G4 R4 S4 Z4 (M4 * H4) := by
    have hs := wk4 hsep_2
    have h_sp := hs; simp only [p4, G4, R4, S4, Z4, M4, H4, sh4, Fm.shift, subst_separatedPowers,
      PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heq_4 : Γ4 ⊢[PRAAx] r0UnitRamifiedPolarEq φ p4 G4 R4 S4 Z4 (M4 * H4) A₀4 I4 S₁4 y4 a4 L4 := by
    have hs := wk4 heq_2
    have h_sp := hs; simp only [p4, G4, R4, S4, Z4, M4, H4, A₀4, I4, S₁4, y4, a4, L4, sh4, Fm.shift,
      subst_r0UnitRamifiedPolarEq, PTm.subst_mul] at h_sp ⊢; exact h_sp
  have heM_H4 : Γ4 ⊢[PRAAx] rem eM4 H4 ≐ zero := by
    have hs := wk4 heM_H; have h_sp := hs; simp only [eM4, H4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heM_M4 : Γ4 ⊢[PRAAx] rem eM4 M4 ≐ rem one M4 := by
    have hs := wk4 heM_M
    have h_sp := hs; simp only [eM4, M4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heH_H4 : Γ4 ⊢[PRAAx] rem eH4 H4 ≐ one := by
    have hs := wk4 heH_H
    have h_sp := hs; simp only [eH4, H4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have heH_M4 : Γ4 ⊢[PRAAx] rem eH4 M4 ≐ zero := by
    have hs := wk4 heH_M; have h_sp := hs; simp only [eH4, M4, sh4, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_zero] at h_sp ⊢; exact h_sp
  have hc_rem : Γ4 ⊢[PRAAx] rem c4 M4 ≐ rem u₀4 M4 := rem_idem hM_4
  have hpx := crt_lift_unit_props hM_4 hH_4 hu₀1_4 hu₀g_4 hc_rem heM_H4 heM_M4 heH_H4 heH_M4 hx1 hxH
  have hpv := crt_lift_unit_props hM_4 hH_4 hu₀1_4 hu₀g_4 hc_rem heM_H4 heM_M4 heH_H4 heH_M4 hv1 hvH
  let ux := crtLiftIdx (c4 * eM4) eH4 (M4 * H4) x
  let uv := crtLiftIdx (c4 * eM4) eH4 (M4 * H4) v
  have hinst := r0_unit_ramified_polar_at φ p4 G4 R4 S4 Z4 (M4 * H4) A₀4 I4 S₁4 y4 a4 L4 ux uv heq_4
    hpx.1 hpx.2.1 hpx.2.2.1 hpv.1 hpv.2.1 hpv.2.2.1
  let shiftExp4 := two * (c4 * eM4)
  let r4 := rem (x + v) H4
  have hrem_xv : Γ4 ⊢[PRAAx] rem (shiftExp4 + eH4 * r4) (M4 * H4) ≐ rem (ux + uv) (M4 * H4) := by
    refine crt_unique_coprime hM_4 hH_4 ndHM_4 ?_ ?_
    · have hceM : Γ4 ⊢[PRAAx] rem (c4 * eM4) M4 ≐ rem c4 M4 :=
        (rem_mul_congr_both hM_pos4 (.eqRefl _) heM_M4).eqTrans
          (congrAp2 remF (Common.mul_one_right c4) (.eqRefl M4))
      have hshM : Γ4 ⊢[PRAAx] rem shiftExp4 M4 ≐ rem (two * c4) M4 :=
        rem_mul_congr_both hM_pos4 (.eqRefl _) hceM
      have heHr : Γ4 ⊢[PRAAx] rem (eH4 * r4) M4 ≐ rem zero M4 :=
        (rem_mul_congr_both hM_pos4 (heH_M4.eqTrans (rem_zero M4).eqSymm) (.eqRefl _)).eqTrans
          (congrAp2 remF (zero_mul r4) (.eqRefl M4))
      have hL := (rem_add_congr hM_pos4 hshM heHr).eqTrans (congrAp2 remF (add_zero _) (.eqRefl M4))
      have hR : Γ4 ⊢[PRAAx] rem (ux + uv) M4 ≐ rem (two * c4) M4 :=
        (rem_add_congr hM_pos4 hpx.2.2.2.1 hpv.2.2.2.1).eqTrans
          (congrAp2 remF (by ipra_ring : Γ4 ⊢[PRAAx] c4 + c4 ≐ two * c4) (.eqRefl M4))
      exact hL.eqTrans hR.eqSymm
    · have hceH : Γ4 ⊢[PRAAx] rem (c4 * eM4) H4 ≐ rem zero H4 :=
        (rem_mul_congr_both hH_pos4 (.eqRefl _) (heM_H4.eqTrans (rem_zero H4).eqSymm)).eqTrans
          (congrAp2 remF (mul_zero c4) (.eqRefl H4))
      have hshH : Γ4 ⊢[PRAAx] rem shiftExp4 H4 ≐ rem zero H4 :=
        (rem_mul_congr_both hH_pos4 (.eqRefl _) hceH).eqTrans
          (congrAp2 remF (mul_zero _) (.eqRefl H4))
      have heHr : Γ4 ⊢[PRAAx] rem (eH4 * r4) H4 ≐ rem (x + v) H4 :=
        (rem_mul_congr_both hH_pos4
          (heH_H4.eqTrans (Division.div_mod_of_lt hH_pos4 hH2_4).andE₂.eqSymm)
          (rem_idem hH1_4)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl H4))
      have hL := (rem_add_congr hH_pos4 hshH heHr).eqTrans (congrAp2 remF (zero_add _) (.eqRefl H4))
      have hpx_rem : Γ4 ⊢[PRAAx] rem ux H4 ≐ rem x H4 :=
        hpx.2.2.2.2.eqTrans (Division.div_mod_of_lt hH_pos4 hxH).andE₂.eqSymm
      have hpv_rem : Γ4 ⊢[PRAAx] rem uv H4 ≐ rem v H4 :=
        hpv.2.2.2.2.eqTrans (Division.div_mod_of_lt hH_pos4 hvH).andE₂.eqSymm
      have hR : Γ4 ⊢[PRAAx] rem (ux + uv) H4 ≐ rem (x + v) H4 :=
        rem_add_congr hH_pos4 hpx_rem hpv_rem
      exact hL.eqTrans hR.eqSymm
  have hRHS_eq : Γ4 ⊢[PRAAx] coeffMul p4 G4 R4 S4
      (coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 shiftExp4))
      (coeffPower p4 G4 R4 S4 (coeffPower p4 G4 R4 S4 Z4 eH4) r4) ≐
      coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 (rem (ux + uv) (M4 * H4))) :=
    (coeff_mul_assoc p4 G4 R4 S4 A₀4 _ _ hp2_4 hG_4 hR_4).eqTrans
      (mul_pair_congr p4 G4 R4 S4 (.eqRefl A₀4)
        ((mul_pair_congr p4 G4 R4 S4 (.eqRefl _)
          (coeff_power_mul p4 G4 R4 S4 Z4 eH4 r4 hp2_4 hG_4 hR_4).eqSymm).eqTrans
          ((coeff_power_add p4 G4 R4 S4 Z4 shiftExp4 (eH4 * r4) hp2_4 hG_4 hR_4).eqSymm.eqTrans
            ((root_power_rem p4 G4 R4 S4 Z4 (M4 * H4) _ hsep_4.andE₁).eqTrans
              (coeff_power_congr p4 G4 R4 S4 (.eqRefl Z4) hrem_xv)))))
  have hLx := crt_unit_seq_at L4 (c4 * eM4) eH4 (M4 * H4) H4 x hxH
  have hLv := crt_unit_seq_at L4 (c4 * eM4) eH4 (M4 * H4) H4 v hvH
  have hL_eq : Γ4 ⊢[PRAAx] coeffScale p4 I4 two (coeffMul p4 I4 zero S₁4 a4
      (coeffMul p4 I4 zero S₁4
        (entry (crtUnitSeq L4 (c4 * eM4) eH4 (M4 * H4) H4) x)
        (entry (crtUnitSeq L4 (c4 * eM4) eH4 (M4 * H4) H4) v))) ≐
      coeffScale p4 I4 two (coeffMul p4 I4 zero S₁4 a4
        (coeffMul p4 I4 zero S₁4 (entry L4 ux) (entry L4 uv))) :=
    scalar_right_congr p4 I4 two (mul_pair_congr p4 I4 zero S₁4 (.eqRefl a4)
      (mul_pair_congr p4 I4 zero S₁4 hLx hLv))
  have hR_eq : Γ4 ⊢[PRAAx] coeffScale p4 I4 one (inst2 φ (coeffMul p4 G4 R4 S4
      (coeffMul p4 G4 R4 S4 A₀4 (coeffPower p4 G4 R4 S4 Z4 shiftExp4))
      (coeffPower p4 G4 R4 S4 (coeffPower p4 G4 R4 S4 Z4 eH4) r4)) y4) ≐
      coeffScale p4 I4 one (inst2 φ (coeffMul p4 G4 R4 S4 A₀4
        (coeffPower p4 G4 R4 S4 Z4 (rem (ux + uv) (M4 * H4)))) y4) :=
    scalar_right_congr p4 I4 one (congrInst2 φ hRHS_eq (.eqRefl y4))
  have hfin := hL_eq.eqTrans (hinst.eqTrans hR_eq.eqSymm)
  have h_sp := hfin; simp only [L_unit, ZH, A₀', shiftExp, shiftExp4, c, c4, r4, p4, G4, R4, S4, Z4, M4, H4,
    A₀4, I4, S₁4, y4, a4, L4, u₀4, eM4, eH4, x, v, sh4, sh2, Syn.shift,
    subst_crtUnitSeq, subst_coeffMul, subst_coeffPower, subst_ap2,
    PTm.subst_mul, two, one, PTm.subst_succ, PTm.subst_zero] at h_sp ⊢; exact h_sp

/-- Unconditional 4-site (`p = 3, H = 5, d = 4`) ramified quadratic-polar prefix-truncation
obstruction for unit scalar `A₀ = 1` over `R₀ = 𝔽₃[X]/(X^I_v)` (`2 ≤ I_v ≤ G`): no polar form
`2 · a · L_u · L_v` in `R₀` can match the prefix truncation of `Z_I^{(u + v) mod 5}`. -/
theorem four_site_ramified_polar_prefix_obstruction_p3_H5
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (G N I_t T S₀ m I_v S₁ a L_seq : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I_t * four ≐ G)
    (hI_t : Γ ⊢[PRAAx] le one I_t) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I_t (pw three m))
    (hI_v : Γ ⊢[PRAAx] le two I_v) (hIG : Γ ⊢[PRAAx] le I_v G) :
    let p := (three : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p four one
    let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I four Z_k
    Γ ⊢[PRAAx] neg (r0RamifiedPolarEq prefixMapBody p G rI T Z_I (num 5) (coeffUnit p G rI T)
      I_v S₁ (pairT p I_v) a L_seq) := by
  intro p A Z_k rI w_I Z_I
  have hy := p3_H5_M2_hyps (n := n) (Γ := Γ)
  have h3_2 := hy.andE₁.andE₁
  have h3_1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two h3_2
  have hG1 := le_trans Common.one_le_two hG
  have hIv1 := le_trans Common.one_le_two hI_v
  have h4N : Γ ⊢[PRAAx] lt four N :=
    lt_of_le_of_lt (le_trans (le_congr (one_mul four) hGI (mul_le_mul_right four hI_t))
      (le_succ_self G)) sizeG
  have hR : Γ ⊢[PRAAx] lt rI (pw p G) :=
    generator_relation_lt p G (substitutionVector p G N A I_t (coeffZero p G)) h3_1
  have h4_2 : Γ ⊢[PRAAx] le two (four : PTm n) := le_trans (le_succ_self two) (le_succ_self three)
  have hsep := tower_residue_separated_powers p G N A I_t four T S₀ m (num 5) Z_k
    hy.andE₁ hG hGI hI_t sizeG h4_2
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N)
  have hr₀ : Γ ⊢[PRAAx] lt zero (num 5 : PTm n) := by
    have he : Γ ⊢[PRAAx] succ (zero : PTm n) + num 4 ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
    exact le_congr (.eqRefl (succ zero)) he (le_add_right (succ zero) (num 4))
  have hk₀ : Γ ⊢[PRAAx] lt zero I_v := lt_of_lt_of_le (le_refl one) hIv1
  have hunit := coord_zero_on_unit p G rI T h3_2 hG1 hR
  have hmul_u : Γ ⊢[PRAAx] coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero) ≐
      coeffUnit p G rI T :=
    (mul_pair_congr p G rI T (.eqRefl _) (coeff_power_zero p G rI T Z_I)).eqTrans
      (unit_square p G rI T h3_2 hG1 hR)
  have hsc_e : Γ ⊢[PRAAx] entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero)) (pairT p I_v)) zero ≐
      rem (entry (coeffUnit p G rI T) zero) p := by
    refine (entry_congr ((congrInst2 prefixMapBody hmul_u (.eqRefl (pairT p I_v))).eqTrans
      (inst2_prefixMapBody p I_v (coeffUnit p G rI T))) (.eqRefl zero)).eqTrans ?_
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at p I_v one (coeffUnit p G rI T) zero hk₀).eqTrans
      (congrAp2 remF (one_mul _) (.eqRefl p))
  have hrem1 : Γ ⊢[PRAAx] rem (entry (coeffUnit p G rI T) zero) p ≐ one :=
    (congrAp2 remF hunit.andE₁ (.eqRefl p)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le h3_1) h3_2).andE₂
  have hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero)) (pairT p I_v)) zero)) := by
    refine .impI ?_
    have hd1 : _ ⊢[PRAAx] rem (one : PTm n) p ≐ zero :=
      (congrAp2 remF (hsc_e.wk.eqTrans hrem1.wk).eqSymm (.eqRefl p)).eqTrans Prf.hyp0
    have h10 : _ ⊢[PRAAx] (one : PTm n) ≐ zero :=
      (Division.div_mod_of_lt (Common.pos_of_one_le h3_1.wk) h3_2.wk).andE₂.eqSymm.eqTrans hd1
    exact succ_ne_zero h10
  exact ramified_polar_prefix_obstruction p G rI T Z_I (num 5) (coeffUnit p G rI T)
    I_v S₁ a L_seq zero zero
    hy.andE₁ (le_refl three) hy.andE₂.andE₁ hy.andE₂.andE₂.andE₁ hy.andE₂.andE₂.andE₂.andE₁
    hG1 hR hI_v hIG hsep hr₀ hk₀ hnz

end RamifiedQuadraticPolarObstruction


end LeanProofs.IPRA.Algebra.FiniteSeries
