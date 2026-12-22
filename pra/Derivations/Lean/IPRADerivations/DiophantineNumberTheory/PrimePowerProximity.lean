import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Pigeonhole

/-!
# Multiplicative Prime-Band Separation, Pigeonhole Power Proximity, and Dilation Phase Windows in iPRA

General Diophantine and multiplicative-approximation derivations inside embedded iPRA (`Prf PRAAx`),
lifted and generalized from the ordinary prime-band progression modules with zero `GRH` imports:

1. **Coprime power distinctness and multiplicative band separation**:
   - `coprime_pow_right`, `unequal_coprime_powers`, `coprime_of_primes_lt`, `unequal_powers`:
     if `2 ≤ u`, `gcd(u, v) = 1`, and `1 ≤ a`, then `u^a ≠ v^b` (specializing to primes `p < q`).
   - `apart`, `scale`, `apart_of_not_dvd`, `multiple_coprime`, `multiple`, `separate_coprime`, `separate`,
     `unique_in_band`: multiplicative `B/(B+1)` separation of `u · q^a` and `r · q^b` across
     arbitrary `q`-power bands and uniqueness of a prime `p ≤ B` inside any narrow window `[L, U]`
     with `B U < (B + 1) L`.
2. **Cross-product integer-bin bounds and discrete base-`q` logarithm**:
   - `bins_both`, `bins`: `⌊H x / u⌋ = ⌊H y / v⌋` with `1 ≤ u ≤ x`, `1 ≤ v ≤ y` implies
     `H x v < (H + 1) y u` and `H y u < (H + 1) x v`.
   - `threshold`, `exponent`, `subst_exponent`, `threshold_at`, `exponent_bounds`, `exponent_mono`:
     bounded search `j = ⌊log_q(p^i)⌋ ≤ i` satisfying `q^j ≤ p^i < q^{j+1}` and monotonicity in `i`.
3. **Pigeonhole multiplicative power proximity (`H/(H+1) < u^a / v^b < (H+1)/H`)**:
   - `color`, `payload`, `subst_payload`, `paint`, `paint_at`, `color_bound`, `early`, `late`,
     `collision`, `cancel_powers`, `firstPower`, `secondPower`, `nearby_coprime`, `nearby`:
     for any coprime integers `2 ≤ u < v` (and in particular any primes `p < q`) and `H ≥ 1`,
     pigeonhole on `0 .. H v` produces exponents `1 ≤ a ≤ H v` and `b ≤ H v` with `u^a ≠ v^b`,
     `H u^a < (H + 1) v^b`, and `H v^b < (H + 1) u^a`.
4. **Cleared log-gap and two-frequency interval-transform floor**:
   - `periodCount`, `periodBound`, `power_le_bound_coprime`, `power_le_bound`,
     `delta_bounds_ordered`, `delta_bounds_coprime`, `delta_bounds_pair`.
   - `intervalEtaDen`, `strip_ratio_of_bounds`, `cosine_half_of_radian`, `transform_floor`,
     `transform_floor_of_coprime`, `transform_floor_of_primes`.
5. **Dilation phase-window geometry `[2πk - 1/2, 2πk + 1/2]`**:
   - `phaseIntervalCount`, `window_width_bounds`, `window_gap_bounds`,
     `cosine_floor_three_quarters`, `phase_window_count_lower`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.DiophantineNumberTheory.PrimePowerProximity

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_coprime_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Coprime Powers and Multiplicative Band Separation -/

/-- If `1 ≤ u` and `gcd(u, v) = 1`, then `gcd(u, v^b) = 1` for every exponent `b`. -/
theorem coprime_pow_right (u v b : PTm n)
    (hu : Γ ⊢[PRAAx] le one u) (huv : Γ ⊢[PRAAx] gcd u v ≐ one) :
    Γ ⊢[PRAAx] gcd u (pw v b) ≐ one :=
  AnalyticNumberTheory.Totient.coprime_pow (Common.pos_of_one_le hu) huv b

private theorem coprime_not_dvd {d y : PTm n} (hd : Γ ⊢[PRAAx] le two d)
    (h : Γ ⊢[PRAAx] gcd d y ≐ one) : Γ ⊢[PRAAx] neg (dvd d y) :=
  .impI (lt_irrefl one _ (le_congr (.eqRefl two)
    (eq_one_of_coprime_dvd (Common.pos_of_two_le hd).wk h.wk Prf.hyp0) hd.wk))

/-- No positive power `u^a` (`a ≥ 1`) of an integer `u ≥ 2` can equal any power `v^b` of an
integer `v` coprime to `u` (`gcd(u, v) = 1`). -/
theorem unequal_coprime_powers (u v a b : PTm n)
    (hu2 : Γ ⊢[PRAAx] le two u) (huv : Γ ⊢[PRAAx] gcd u v ≐ one) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (pw u a ≐ pw v b) := by
  have hu := Common.pos_of_two_le hu2
  have hcop := coprime_pow_right u v b (le_trans Common.one_le_two hu2) huv
  have hfac : Γ ⊢[PRAAx] pw u a ≐ u * pw u (pred a) :=
    (congrAp2 powF (Common.pos_of_one_le ha) (.eqRefl u)).eqTrans
      ((pw_succ u (pred a)).eqTrans (mul_comm _ _))
  have div := dvd_of_eq' hu (w := pw u (pred a)) hfac
  exact .impI (.impE (coprime_not_dvd hu2 hcop).wk (dvd_congr Prf.hyp0 div.wk))

/-- Any two primes `p < q` are coprime (`gcd(p, q) = 1`). -/
theorem coprime_of_primes_lt (p q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] gcd p q ≐ one :=
  Gcd.gcd_distinct_primes hp hq (Common.ne_of_lt h)

/-- Distinct primes `p < q` have disjoint powers `p^a ≠ q^b` whenever `1 ≤ a`. -/
theorem unequal_powers (p q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] lt p q) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (pw p a ≐ pw q b) :=
  unequal_coprime_powers p q a b hp.andE₁ (coprime_of_primes_lt p q hp hq h) ha

/-- Cross-multiplied `(B + 1)/B` multiplicative separation predicate between `x` and `y`. -/
def apart (B x y : PTm n) : Fm PTm n :=
  le (succ B * x) (B * y) ⋎ le (succ B * y) (B * x)

/-- `apart B` is invariant under right multiplication by any factor `c`. -/
theorem scale (B x y c : PTm n) (h : Γ ⊢[PRAAx] apart B x y) :
    Γ ⊢[PRAAx] apart B (x * c) (y * c) := by
  unfold apart at h ⊢
  ipra_cases h as [l, r]
  · refine .orI₁ ?_
    ipra_le 𝔞 c * sl l
  · refine .orI₂ ?_
    ipra_le 𝔞 c * sl r

private theorem apart_of_ne {u x B : PTm n} (miss : Γ ⊢[PRAAx] neg (x ≐ u))
    (cap : Γ ⊢[PRAAx] le u B) : Γ ⊢[PRAAx] apart B u x := by
  ipra_cases (Order.lt_or_gt_of_ne miss) as [lo, hi] with [cap]
  · refine .orI₂ ?_
    ipra_le (𝔞 B + 1) * sl lo + sl cap + 1
  · refine .orI₁ ?_
    ipra_le 𝔞 B * sl hi + sl cap

/-- If `r ≥ 2` does not divide `u ≤ B`, every multiple of `r` is separated from `u`. -/
theorem apart_of_not_dvd {u r B : PTm n} (k : PTm n) (hr : Γ ⊢[PRAAx] le two r)
    (miss : Γ ⊢[PRAAx] neg (dvd r u)) (cap : Γ ⊢[PRAAx] le u B) :
    Γ ⊢[PRAAx] apart B u (r * k) :=
  let div := dvd_of_eq' (Common.pos_of_two_le hr) (w := k) (.eqRefl (r * k))
  apart_of_ne (.impI (.impE miss.wk (dvd_congr Prf.hyp0 div.wk))) cap

/-- Any `1 ≤ u ≤ B` coprime to `r ≥ 2` is `B`-apart from every multiple `r * k`. -/
theorem multiple_coprime (u r B k : PTm n)
    (_hu1 : Γ ⊢[PRAAx] le one u) (hr : Γ ⊢[PRAAx] le two r)
    (hcop : Γ ⊢[PRAAx] gcd u r ≐ one) (cap : Γ ⊢[PRAAx] le u B) :
    Γ ⊢[PRAAx] apart B u (r * k) :=
  apart_of_not_dvd k hr (coprime_not_dvd hr (Gcd.coprime_symm hcop)) cap

/-- Any prime `p ≤ B` is `B`-apart from every multiple `r * k` of `r ≥ 2` with `r ≠ p`. -/
theorem multiple (p r B k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le two r) (ne : Γ ⊢[PRAAx] neg (r ≐ p)) (cap : Γ ⊢[PRAAx] le p B) :
    Γ ⊢[PRAAx] apart B p (r * k) :=
  apart_of_not_dvd k hr (.impI (ne.wk.impE (prime_eq_of_dvd hp.wk hr.wk Prf.hyp0))) cap

private theorem lift_coprime_band (u r B q a b : PTm n)
    (hu1 : Γ ⊢[PRAAx] le one u) (hr : Γ ⊢[PRAAx] le two r)
    (hcop : Γ ⊢[PRAAx] gcd u r ≐ one)
    (cap : Γ ⊢[PRAAx] le u B) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] apart B (u * pw q a) (r * pw q b) := by
  have h := scale _ _ _ (pw q a) (multiple_coprime _ _ _ (pw q (monus b a)) hu1 hr hcop cap)
  have e : Γ ⊢[PRAAx] r * pw q b ≐ r * pw q (monus b a) * pw q a := by
    refine (congrMul (.eqRefl _) ((congrAp2 powF (eq_add_of_le hab) (.eqRefl q)).eqTrans
      (pw_add _ _ _))).eqTrans ?_
    ipra_ring
  unfold apart at h ⊢
  ipra_rw [e]
  exact h

/-- Any two coprime integers `2 ≤ u, r ≤ B` (`gcd(u, r) = 1`) remain `B`-apart across arbitrary
powers `u · q^a` and `r · q^b` of any base `q`. -/
theorem separate_coprime (u r B q a b : PTm n)
    (hu : Γ ⊢[PRAAx] le two u) (hr : Γ ⊢[PRAAx] le two r)
    (hcop : Γ ⊢[PRAAx] gcd u r ≐ one)
    (cu : Γ ⊢[PRAAx] le u B) (cr : Γ ⊢[PRAAx] le r B) :
    Γ ⊢[PRAAx] apart B (u * pw q a) (r * pw q b) := by
  have hu1 : Γ ⊢[PRAAx] le one u := le_trans Common.one_le_two hu
  have hr1 : Γ ⊢[PRAAx] le one r := le_trans Common.one_le_two hr
  have hrcop := Gcd.coprime_symm hcop
  ipra_cases (le_total a b) as [l, r'] with [hu, hu1, hr, hr1, hcop, hrcop, cu, cr]
  · exact lift_coprime_band u r B q a b hu1 hr hcop cu l
  · exact .orE (lift_coprime_band r u B q b a hr1 hu hrcop cr r')
      (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)

/-- Any two distinct primes `p, r ≤ B` remain `B`-apart across arbitrary powers `p · q^a` and
`r · q^b` of any base `q`. -/
theorem separate (p r B q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r) (ne : Γ ⊢[PRAAx] neg (r ≐ p))
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B) :
    Γ ⊢[PRAAx] apart B (p * pw q a) (r * pw q b) :=
  separate_coprime p r B q a b hp.andE₁ hr.andE₁ (Gcd.gcd_distinct_primes hp hr (Order.ne_symm ne)) cp cr

/-- Inside any scaled multiplicative window `[L, U]` of relative width `B U < (B + 1) L`, at most
one prime `p ≤ B` can appear among all `q`-power band translates `p · q^a · s`. -/
theorem unique_in_band (p r B q a b s L U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r)
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B)
    (width : Γ ⊢[PRAAx] lt (B * U) (succ B * L))
    (x : Γ ⊢[PRAAx] le L (p * pw q a * s) ⋏ le (p * pw q a * s) U)
    (y : Γ ⊢[PRAAx] le L (r * pw q b * s) ⋏ le (r * pw q b * s) U) :
    Γ ⊢[PRAAx] r ≐ p := by
  ipra_cases (eq_or_ne r p) as [hit, miss] with [hp, hr, cp, cr, width, x, y]
  · exact hit
  have h := scale _ _ _ s (separate _ _ _ q a b hp hr miss cp cr)
  refine le_lt_absurd _ ?_ width
  unfold apart at h
  ipra_cases h as [l, r'] with [x, y]
  · exact le_trans (mul_le_mul_left _ x.andE₁) (le_trans l (mul_le_mul_left _ y.andE₂))
  · exact le_trans (mul_le_mul_left _ y.andE₁) (le_trans r' (mul_le_mul_left _ x.andE₂))

/-! ## Section 2: Cross-Product Integer Bins and Discrete Base-`q` Logarithm -/

private theorem bin_upper (H x y u v : PTm n)
    (hy : Γ ⊢[PRAAx] le v y) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H * x) u ≐ quo (H * y) v) :
    Γ ⊢[PRAAx] lt (H * (x * v)) (succ H * (y * u)) := by
  have upper := Division.lt_mul_succ_quo (x := H * x) (Common.pos_of_one_le hu)
  have lower := Division.mul_quo_le (x := H * y) (Common.pos_of_one_le hv)
  ipra_rw [he] at upper
  ipra_le 𝔞 v * sl upper + 𝔞 u * sl lower + 𝔞 u * sl hy + sl hv

/-- Two ratios `x/u ≥ 1` and `y/v ≥ 1` falling in the same integer bin `⌊H x / u⌋ = ⌊H y / v⌋`
satisfy both cross-multiplied bounds `H x v < (H + 1) y u` and `H y u < (H + 1) x v`. -/
theorem bins_both (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H * x) u ≐ quo (H * y) v) :
    Γ ⊢[PRAAx] lt (H * (x * v)) (succ H * (y * u)) ⋏ lt (H * (y * u)) (succ H * (x * v)) :=
  .andI (bin_upper H x y u v hy hu hv he) (bin_upper H y x v u hx hv hu he.eqSymm)

/-- One-sided form of `bins_both`. -/
theorem bins (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H * x) u ≐ quo (H * y) v) :
    Γ ⊢[PRAAx] lt (H * (x * v)) (succ H * (y * u)) :=
  (bins_both H x y u v hx hy hu hv he).andE₁

/-- Search body testing `x < q^{j+1}` via `monus (x + 1) (q^{j+1}) = 0`. -/
def threshold : PTm 2 :=
  monus (succ (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0)))

/-- Discrete base-`q` logarithm `⌊log_q(p^i)⌋` computed by bounded search below `i + 1`. -/
def exponent (p q i : PTm n) : PTm n :=
  Search.mu threshold (succ i) (pairT q (pw p i))

ipra_subst exponent [Search.mu]

theorem threshold_at (q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 threshold i (pairT q x) ≐ monus (succ x) (pw q (succ i)) := by
  ipra_eval [threshold]

/-- For `1 ≤ p ≤ q` and `2 ≤ q`, `j = exponent p q i` satisfies `j ≤ i` and `q^j ≤ p^i < q^j · q`. -/
theorem exponent_bounds (p q i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) :
    let j := exponent p q i
    Γ ⊢[PRAAx] le j i ⋏ le (pw q j) (pw p i) ⋏ lt (pw p i) (pw q j * q) := by
  intro j
  have last : Γ ⊢[PRAAx] lt (pw p i) (pw q (succ i)) := by
    ipra_rw [pw_succ]
    have a := pw_one_le (le_trans hp h) i
    have b := pw_le_pw i h
    ipra_le sl b + sl a + 𝔞 (pw q i) * sl hq
  have found := Search.search_found ((threshold_at _ _ _).eqTrans last) (Order.lt_succ_of_le (le_refl i))
  refine .andI found.andE₂.andE₂ (.andI ?_ ?_)
  · ipra_cases (lt_or_le zero j) as [pos, z] with [hp]
    · have e := Common.pos_of_one_le pos
      have m := Search.search_minimal (f := threshold) (N := succ i) (x := pairT q (pw p i))
        (show _ ⊢[PRAAx] lt (pred j) j from le_congr (.eqRefl _) e.eqSymm (le_refl _))
      ipra_cases (lt_or_le (pw p i) (pw q j)) as [bad, good] with [e, m]
      · ipra_rw [e] at bad
        exact .botE _ (m.impE ((threshold_at _ _ _).eqTrans bad))
      · exact good
    · have e := le_antisymm z (zero_le _)
      ipra_rw [e, pw_zero]
      exact pw_one_le hp _
  · ipra_rw [← pw_succ]
    exact (threshold_at _ _ _).eqSymm.eqTrans found.andE₂.andE₁

/-- Monotonicity of `i ↦ exponent p q i = ⌊log_q(p^i)⌋` for `1 ≤ p ≤ q` and `2 ≤ q`. -/
theorem exponent_mono (p q i j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (ij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (exponent p q i) (exponent p q j) := by
  have a := (exponent_bounds _ _ i hp hq h).andE₂.andE₁
  have b := (exponent_bounds _ _ j hp hq h).andE₂.andE₂
  have c := le_trans a (pw_le_pw_exp hp ij)
  have u := le_trans hp h
  ipra_cases (lt_or_le (exponent p q j) (exponent p q i)) as [bad, ok] with [b, c, u]
  · have d := pw_le_pw_exp u bad
    ipra_rw [pw_succ] at d
    exact le_lt_absurd _ (le_trans d c) b
  · exact ok

/-! ## Section 3: Pigeonhole Multiplicative Power Proximity -/

/-- Integer bin `⌊H · p^i / q^{⌊log_q(p^i)⌋}⌋ ∈ [H, H q)`. -/
def color (p q H i : PTm n) : PTm n :=
  quo (H * pw p i) (pw q (exponent p q i))

/-- Packed parameter triple `(p, (q, H))`. -/
def payload (p q H : PTm n) : PTm n := pairT p (pairT q H)

/-- Two-variable coloring term evaluating to `color p q H i` on `(i, payload p q H)`. -/
def paint : PTm 2 :=
  color (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst payload

theorem paint_at (p q H i : PTm n) :
    Γ ⊢[PRAAx] inst2 paint i (payload p q H) ≐ color p q H i := by
  ipra_eval [paint, payload, color, exponent, Search.mu]

/-- Every `color p q H i` lies strictly below `H * q`. -/
theorem color_bound (p q H i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (color p q H i) (H * q) := by
  have a := (exponent_bounds _ _ i hp hq h).andE₂.andE₂
  have b := pw_one_le (le_trans hp h) (exponent p q i)
  refine Division.quo_lt_of_lt_mul (Common.pos_of_one_le b) ?_
  exact lt_congr (.eqRefl _) (by ipra_ring) (Order.mul_lt_mul_left hh a)

/-- First pigeonhole collision index `i < j ≤ H * q` for `color p q H`. -/
def early (p q H : PTm n) : PTm n := Pigeonhole.phpI paint (H * q) (payload p q H)

/-- Second pigeonhole collision index `i < j ≤ H * q` for `color p q H`. -/
def late (p q H : PTm n) : PTm n := Pigeonhole.phpJ paint (H * q) (payload p q H)

/-- Among the `H * q + 1` exponents `0 .. H * q`, `early` and `late` collide in `color p q H`. -/
theorem collision (p q H : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    let i := early p q H
    let j := late p q H
    Γ ⊢[PRAAx] lt i j ⋏ le j (H * q) ⋏ (color p q H i ≐ color p q H j) := by
  have r : Γ ⊢[PRAAx] Permutation.rangeAll paint (H * q) (payload p q H) := by
    unfold Permutation.rangeAll
    ipra_enter with [hp, hq, h, hh] using [subst_payload]
    exact lt_congr (paint_at _ _ _ _).eqSymm (.eqRefl _) (color_bound _ _ _ _ hp hq h hh)
  have a := Pigeonhole.pigeonhole r
  exact .andI a.andE₁ (.andI a.andE₂.andE₁
    ((paint_at _ _ _ _).eqSymm.eqTrans (a.andE₂.andE₂.eqTrans (paint_at _ _ _ _))))

private theorem factor_pow (p i j : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] pw p j ≐ pw p i * pw p (monus j i) :=
  (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)

/-- Cancel common base powers `p^i` and `q^u` from two-sided cross-multiplied bin bounds. -/
theorem cancel_powers (p q H i j u v : PTm n)
    (ij : Γ ⊢[PRAAx] le i j) (uv : Γ ⊢[PRAAx] le u v)
    (a : Γ ⊢[PRAAx] lt (H * (pw p i * pw q v)) (succ H * (pw p j * pw q u)))
    (b : Γ ⊢[PRAAx] lt (H * (pw p j * pw q u)) (succ H * (pw p i * pw q v))) :
    let x := pw p (monus j i)
    let y := pw q (monus v u)
    Γ ⊢[PRAAx] lt (H * x) (succ H * y) ⋏ lt (H * y) (succ H * x) := by
  ipra_rw [factor_pow _ _ _ ij, factor_pow _ _ _ uv] at a
  ipra_rw [factor_pow _ _ _ ij, factor_pow _ _ _ uv] at b
  intro x y
  refine .andI (Order.lt_of_mul_lt_mul_left (c := pw p i * pw q u) ?_)
    (Order.lt_of_mul_lt_mul_left (c := pw p i * pw q u) ?_)
  · exact lt_congr (by ipra_ring) (by ipra_ring) b
  · exact lt_congr (by ipra_ring) (by ipra_ring) a

/-- First exponent `a = late(p, q, H) - early(p, q, H)` producing nearby powers `p^a` and `q^b`. -/
def firstPower (p q H : PTm n) : PTm n :=
  monus (late p q H) (early p q H)

/-- Second exponent `b = exponent(p, q, late) - exponent(p, q, early)`. -/
def secondPower (p q H : PTm n) : PTm n :=
  monus (exponent p q (late p q H)) (exponent p q (early p q H))

/-- General coprime multiplicative power proximity: for any integers `2 ≤ u ≤ v` with `gcd(u, v) = 1`
and `H ≥ 1`, `a = firstPower u v H` and `b = secondPower u v H` satisfy `1 ≤ a ≤ H v`, `b ≤ H v`,
`u^a ≠ v^b`, `H u^a < (H + 1) v^b`, and `H v^b < (H + 1) u^a`. -/
theorem nearby_coprime (u v H : PTm n)
    (hu2 : Γ ⊢[PRAAx] le two u) (huv : Γ ⊢[PRAAx] le u v)
    (hcop : Γ ⊢[PRAAx] gcd u v ≐ one) (hh : Γ ⊢[PRAAx] le one H) :
    let a := firstPower u v H
    let b := secondPower u v H
    let x := pw u a
    let y := pw v b
    Γ ⊢[PRAAx] le one a ⋏ le a (H * v) ⋏ le b (H * v) ⋏ neg (x ≐ y) ⋏
      lt (H * x) (succ H * y) ⋏ lt (H * y) (succ H * x) := by
  let i := early u v H
  let j := late u v H
  have u1 : Γ ⊢[PRAAx] le one u := le_trans Common.one_le_two hu2
  have hv2 : Γ ⊢[PRAAx] le two v := le_trans hu2 huv
  have v1 : Γ ⊢[PRAAx] le one v := le_trans Common.one_le_two hv2
  have hit := collision u v H u1 hv2 huv hh
  have ij := le_of_lt hit.andE₁
  have cap := hit.andE₂.andE₁
  have e := exponent_bounds u v i u1 hv2 huv
  have f := exponent_bounds u v j u1 hv2 huv
  have t := bins_both H (pw u i) (pw u j) _ _ e.andE₂.andE₁ f.andE₂.andE₁
    (pw_one_le v1 _) (pw_one_le v1 _) hit.andE₂.andE₂
  have d := exponent_mono u v i j u1 hv2 huv ij
  have ha := Common.one_le_monus_of_lt i j hit.andE₁
  exact .andI ha (.andI (le_trans (Common.monus_le_self _ _) cap)
    (.andI (le_trans (Common.monus_le_self _ _) (le_trans f.andE₁ cap))
      (.andI (unequal_coprime_powers _ _ _ _ hu2 hcop ha)
        (cancel_powers _ _ _ _ _ _ _ ij d t.andE₁ t.andE₂))))

/-- Prime specialization of `nearby_coprime`: for primes `p < q` and `H ≥ 1`, produces distinct
powers `p^a` and `q^b` (`1 ≤ a ≤ H q`, `b ≤ H q`) with ratio strictly between `H/(H+1)` and `(H+1)/H`. -/
theorem nearby (p q H : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) :
    let a := firstPower p q H
    let b := secondPower p q H
    let x := pw p a
    let y := pw q b
    Γ ⊢[PRAAx] le one a ⋏ le a (H * q) ⋏ le b (H * q) ⋏ neg (x ≐ y) ⋏
      lt (H * x) (succ H * y) ⋏ lt (H * y) (succ H * x) :=
  nearby_coprime p q H hp.andE₁ (le_of_lt h) (coprime_of_primes_lt p q hp hq h) hh

/-! ## Section 4: Cleared Log-Gap and Two-Frequency Interval-Transform Floor -/

/-- Pigeonhole exponent horizon `H * q`. -/
def periodCount (q H : PTm n) : PTm n := H * q

/-- Uniform power bound `q^(H * q)` dominating both `p^(firstPower p q H)` and `q^(secondPower p q H)`. -/
def periodBound (q H : PTm n) : PTm n := pw q (periodCount q H)

/-- General coprime upper and lower bounds `1 ≤ u^a ≤ U` and `1 ≤ v^b ≤ U` with `U = v^(H * v)`. -/
theorem power_le_bound_coprime (u v H : PTm n)
    (hu2 : Γ ⊢[PRAAx] le two u) (huv : Γ ⊢[PRAAx] le u v)
    (hcop : Γ ⊢[PRAAx] gcd u v ≐ one) (hh : Γ ⊢[PRAAx] le one H) :
    let x := pw u (firstPower u v H)
    let y := pw v (secondPower u v H)
    let U := periodBound v H
    Γ ⊢[PRAAx] le one x ⋏ le x U ⋏ le one y ⋏ le y U := by
  intro x y U
  have u1 := le_trans Common.one_le_two hu2
  have v1 := le_trans u1 huv
  have nb := nearby_coprime u v H hu2 huv hcop hh
  exact .andI (pw_one_le u1 _)
    (.andI (le_trans (pw_le_pw _ huv) (pw_le_pw_exp v1 nb.andE₂.andE₁))
      (.andI (pw_one_le v1 _) (pw_le_pw_exp v1 nb.andE₂.andE₂.andE₁)))

/-- Prime specialization of `power_le_bound_coprime`. -/
theorem power_le_bound (p q H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) :
    let x := pw p (firstPower p q H)
    let y := pw q (secondPower p q H)
    let U := periodBound q H
    Γ ⊢[PRAAx] le one x ⋏ le x U ⋏ le one y ⋏ le y U :=
  power_le_bound_coprime p q H hp.andE₁ (le_of_lt h) (coprime_of_primes_lt p q hp hq h) hh

/-- Cleared log-gap enclosure `1/U ≤ A/B < 1/H` (`B ≤ A U` and `H A < B`) for any ordered pair
`1 ≤ u < v ≤ U` with `H v < (H + 1) u` and rational `A/B` trapped between `(v - u)/v` and `(v - u)/u`. -/
theorem delta_bounds_ordered (H u v U A B : PTm n)
    (_hH : Γ ⊢[PRAAx] le one H) (_hu : Γ ⊢[PRAAx] le one u)
    (hvU : Γ ⊢[PRAAx] le v U) (huv : Γ ⊢[PRAAx] lt u v)
    (hgap : Γ ⊢[PRAAx] lt (H * v) (succ H * u)) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : Γ ⊢[PRAAx] le (B * monus v u) (A * v))
    (hhi : Γ ⊢[PRAAx] le (A * u) (B * monus v u)) :
    Γ ⊢[PRAAx] le B (A * U) ⋏ lt (H * A) B := by
  let d := monus v u
  have hd1 : Γ ⊢[PRAAx] le one d := Common.one_le_monus_of_lt u v huv
  have veq : Γ ⊢[PRAAx] v ≐ u + d := eq_add_of_le (le_of_lt huv)
  have hgap' : Γ ⊢[PRAAx] lt (H * (u + d)) (succ H * u) :=
    lt_congr (congrMul (.eqRefl _) veq) (.eqRefl _) hgap
  refine .andI (by ipra_le sl hlo + 𝔞 A * sl hvU + 𝔞 B * sl hd1) ?_
  ipra_cases (lt_or_le (H * A) B) as [ok, bad] with [hgap', hhi, hB]
  · exact ok
  refine .botE _ (not_succ_le_self zero _ ?_)
  ipra_le 𝔞 B * sl hgap' + 𝔞 H * sl hhi + 𝔞 u * sl bad + sl hB

/-- Cleared log-gap enclosure `1 / v^(H v) ≤ A / B < 1 / H` for nearby powers of coprime `2 ≤ u ≤ v`. -/
theorem delta_bounds_coprime (u v H A B : PTm n)
    (hu2 : Γ ⊢[PRAAx] le two u) (huv : Γ ⊢[PRAAx] le u v)
    (hcop : Γ ⊢[PRAAx] gcd u v ≐ one) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw u (firstPower u v H); let y := pw v (secondPower u v H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B * monus y x) (A * y)) ⋏ (lt y x ⟶ le (B * monus x y) (A * x)))
    (hhi : let x := pw u (firstPower u v H); let y := pw v (secondPower u v H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A * x) (B * monus y x)) ⋏ (lt y x ⟶ le (A * y) (B * monus x y))) :
    Γ ⊢[PRAAx] le B (A * periodBound v H) ⋏ lt (H * A) B := by
  let x := pw u (firstPower u v H)
  let y := pw v (secondPower u v H)
  have nb := nearby_coprime u v H hu2 huv hcop hh
  have bd := power_le_bound_coprime u v H hu2 huv hcop hh
  ipra_cases (lt_or_le x y) as [hxy, hyx] with [hh, nb, bd, hB, hlo, hhi]
  · exact delta_bounds_ordered H x y (periodBound v H) A B hh bd.andE₁
      bd.andE₂.andE₂.andE₂ Prf.hyp0 nb.andE₂.andE₂.andE₂.andE₂.andE₂ hB
      (hlo.andE₁.impE Prf.hyp0) (hhi.andE₁.impE Prf.hyp0)
  · refine .orE (lt_or_eq_of_le hyx) ?_ (.botE _ (.impE nb.andE₂.andE₂.andE₂.andE₁.wk Prf.hyp0.eqSymm))
    exact delta_bounds_ordered H y x (periodBound v H) A B hh.wk bd.wk.andE₂.andE₂.andE₁
      bd.wk.andE₂.andE₁ Prf.hyp0 nb.wk.andE₂.andE₂.andE₂.andE₂.andE₁ hB.wk
      (hlo.wk.andE₂.impE Prf.hyp0) (hhi.wk.andE₂.impE Prf.hyp0)

/-- Prime specialization of `delta_bounds_coprime`. -/
theorem delta_bounds_pair (p q H A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B * monus y x) (A * y)) ⋏ (lt y x ⟶ le (B * monus x y) (A * x)))
    (hhi : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A * x) (B * monus y x)) ⋏ (lt y x ⟶ le (A * y) (B * monus x y))) :
    Γ ⊢[PRAAx] le B (A * periodBound q H) ⋏ lt (H * A) B :=
  delta_bounds_coprime p q H A B hp.andE₁ (le_of_lt h) (coprime_of_primes_lt p q hp hq h)
    hh hB hlo hhi

/-- Denominator `4 · (H q) · U^2` of the two-frequency interval-transform floor `η = 1 / (4 n U^2)`. -/
def intervalEtaDen (q H : PTm n) : PTm n :=
  num 4 * periodCount q H * (periodBound q H * periodBound q H)

/-- Dichotomy splitting a two-sided ratio `1/U ≤ r_N / r_D ≤ U` into `[1/U, 1]` or `[1, U]`. -/
theorem strip_ratio_of_bounds (U rN rD : PTm n)
    (h1 : Γ ⊢[PRAAx] le rD (U * rN)) (h2 : Γ ⊢[PRAAx] le rN (U * rD)) :
    Γ ⊢[PRAAx] (le rN rD ⋏ le rD (U * rN)) ⋎ (le rD rN ⋏ le rN (U * rD)) := by
  ipra_cases (le_total rN rD) as [hle, hge] with [h1, h2]
  · exact .orI₁ (.andI hle h1)
  · exact .orI₂ (.andI hge h2)

/-- Cleared one-radian quadratic cosine margin `1 - (a/b)^2 / 2 ≥ 1/2` for `a ≤ b`. -/
theorem cosine_half_of_radian (a b : PTm n)
    (_hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (b * b + a * a) (two * b * b) ⋏ le (b * b) (monus (two * b * b) (a * a)) := by
  have hsq : Γ ⊢[PRAAx] le (a * a) (b * b) := sq_le_sq hab
  have h2sq : Γ ⊢[PRAAx] le (a * a) (two * b * b) := by ipra_le sl hsq + 𝔞 b * 𝔞 b
  refine .andI (by ipra_le sl hsq) ?_
  have heq := eq_add_of_le h2sq
  ipra_le sl hsq with natEq heq

/-- General cleared-denominator lower bound `1 / (4 N U^2) ≤ N_f / D_f` (`D_f ≤ 4 N U^2 N_f`)
for the maximum of two interval transforms whose frequencies have log-gap `A/B ≥ 1/U`. -/
theorem transform_floor (N U A B a b m₀ M₀ d₀ Nd Dd Nf Df : PTm n)
    (_hN : Γ ⊢[PRAAx] le one N) (_hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (_hm₀ : Γ ⊢[PRAAx] le one m₀) (hd₀ : Γ ⊢[PRAAx] le one d₀) (_hDd : Γ ⊢[PRAAx] le one Dd)
    (hBU : Γ ⊢[PRAAx] le B (A * U)) (hM₀ : Γ ⊢[PRAAx] le M₀ (U * m₀))
    (hdiv : Γ ⊢[PRAAx] le (A * m₀ * Dd) (two * B * d₀ * Nd))
    (hDF : Γ ⊢[PRAAx] le (Nd * d₀ * Df) ((a + b) * M₀ * Dd * Nf)) :
    Γ ⊢[PRAAx] le Df (num 4 * N * U * U * Nf) := by
  have hA : Γ ⊢[PRAAx] le one A := by
    ipra_cases (lt_or_le zero A) as [pos, z] with [hB, hBU]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hB + sl hBU + 𝔞 U * sl z
  have hNd : Γ ⊢[PRAAx] le one Nd := by
    ipra_cases (lt_or_le zero Nd) as [pos, z] with [hA, _hm₀, _hDd, hdiv]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hdiv + 𝔞 A * 𝔞 m₀ * sl _hDd + 𝔞 A * sl _hm₀ + sl hA + 2 * 𝔞 B * 𝔞 d₀ * sl z
  have h1 : Γ ⊢[PRAAx] le (Nd * d₀ * Df) (two * N * U * m₀ * Dd * Nf) := by
    ipra_le sl hDF + (sl ha + sl hb) * 𝔞 M₀ * 𝔞 Dd * 𝔞 Nf +
      2 * 𝔞 N * 𝔞 Dd * 𝔞 Nf * sl hM₀
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hA (Common.one_le_mul _ _ hNd hd₀))
  ipra_le 𝔞 A * sl h1 + 2 * 𝔞 N * 𝔞 U * 𝔞 Nf * sl hdiv +
    4 * 𝔞 N * 𝔞 U * 𝔞 Nf * 𝔞 Nd * 𝔞 d₀ * sl hBU

/-- Coprime-base specialization of `transform_floor` using `delta_bounds_coprime`. -/
theorem transform_floor_of_coprime (u v H A B a b m₀ M₀ d₀ Nd Dd Nf Df : PTm n)
    (hu2 : Γ ⊢[PRAAx] le two u) (huv : Γ ⊢[PRAAx] le u v)
    (hcop : Γ ⊢[PRAAx] gcd u v ≐ one) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw u (firstPower u v H); let y := pw v (secondPower u v H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B * monus y x) (A * y)) ⋏ (lt y x ⟶ le (B * monus x y) (A * x)))
    (hhi : let x := pw u (firstPower u v H); let y := pw v (secondPower u v H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A * x) (B * monus y x)) ⋏ (lt y x ⟶ le (A * y) (B * monus x y)))
    (ha : Γ ⊢[PRAAx] le a (periodCount v H)) (hb : Γ ⊢[PRAAx] le b (periodCount v H))
    (hm₀ : Γ ⊢[PRAAx] le one m₀) (hd₀ : Γ ⊢[PRAAx] le one d₀) (hDd : Γ ⊢[PRAAx] le one Dd)
    (hM₀ : Γ ⊢[PRAAx] le M₀ (periodBound v H * m₀))
    (hdiv : Γ ⊢[PRAAx] le (A * m₀ * Dd) (two * B * d₀ * Nd))
    (hDF : Γ ⊢[PRAAx] le (Nd * d₀ * Df) ((a + b) * M₀ * Dd * Nf)) :
    Γ ⊢[PRAAx] le Df (intervalEtaDen v H * Nf) := by
  have hv1 := le_trans (le_trans Common.one_le_two hu2) huv
  have hN : Γ ⊢[PRAAx] le one (periodCount v H) := Common.one_le_mul _ _ hh hv1
  have hU : Γ ⊢[PRAAx] le one (periodBound v H) := pw_one_le hv1 _
  have dlt := (delta_bounds_coprime u v H A B hu2 huv hcop hh hB hlo hhi).andE₁
  have done := transform_floor (periodCount v H) (periodBound v H) A B a b m₀ M₀ d₀ Nd Dd Nf Df
    hN hU hB ha hb hm₀ hd₀ hDd dlt hM₀ hdiv hDF
  unfold intervalEtaDen
  ipra_le sl done

/-- Prime specialization of `transform_floor_of_coprime`. -/
theorem transform_floor_of_primes (p q H A B a b m₀ M₀ d₀ Nd Dd Nf Df : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B * monus y x) (A * y)) ⋏ (lt y x ⟶ le (B * monus x y) (A * x)))
    (hhi : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A * x) (B * monus y x)) ⋏ (lt y x ⟶ le (A * y) (B * monus x y)))
    (ha : Γ ⊢[PRAAx] le a (periodCount q H)) (hb : Γ ⊢[PRAAx] le b (periodCount q H))
    (hm₀ : Γ ⊢[PRAAx] le one m₀) (hd₀ : Γ ⊢[PRAAx] le one d₀) (hDd : Γ ⊢[PRAAx] le one Dd)
    (hM₀ : Γ ⊢[PRAAx] le M₀ (periodBound q H * m₀))
    (hdiv : Γ ⊢[PRAAx] le (A * m₀ * Dd) (two * B * d₀ * Nd))
    (hDF : Γ ⊢[PRAAx] le (Nd * d₀ * Df) ((a + b) * M₀ * Dd * Nf)) :
    Γ ⊢[PRAAx] le Df (intervalEtaDen q H * Nf) :=
  transform_floor_of_coprime p q H A B a b m₀ M₀ d₀ Nd Dd Nf Df
    hp.andE₁ (le_of_lt h) (coprime_of_primes_lt p q hp hq h) hh hB hlo hhi
    ha hb hm₀ hd₀ hDd hM₀ hdiv hDF

/-! ## Section 5: Dilation Phase-Window Width, Gap, Cosine-Floor, and Count Bounds -/

/-- Number of guaranteed full phase intervals `[2πk - 1/2, 2πk + 1/2]` in a log-dilation window of
length `L` at ordinate `y / D` and rational `2π ≈ Pπ / Qπ`. -/
def phaseIntervalCount (D y Pπ Qπ L : PTm n) : PTm n :=
  monus (quo (L * y * Qπ) (D * Pπ)) one

/-- Width bounds `1 / H ≤ width < 16` (cleared by `y · Qπ`) for phase windows when `1/16 < y/D ≤ H`. -/
theorem window_width_bounds (H D y _Pπ Qπ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Qπ) (hlo : Γ ⊢[PRAAx] lt D (num 16 * y))
    (hhi : Γ ⊢[PRAAx] le y (H * D)) :
    Γ ⊢[PRAAx] le (y * Qπ) (H * D * Qπ) ⋏ lt (D * Qπ) (num 16 * y * Qπ) :=
  .andI (by ipra_le 𝔞 Qπ * sl hhi) (by ipra_le 𝔞 Qπ * sl hlo + sl hQ)

/-- Gap bounds `(2π - 1) / H ≤ gap < 16 (2π - 1)` between adjacent phase windows when `1/16 < y/D ≤ H`. -/
theorem window_gap_bounds (H D y Pπ Qπ : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hπ : Γ ⊢[PRAAx] lt Qπ Pπ)
    (hlo : Γ ⊢[PRAAx] lt D (num 16 * y)) (hhi : Γ ⊢[PRAAx] le y (H * D)) :
    Γ ⊢[PRAAx] le one (monus Pπ Qπ * D) ⋏ le (monus Pπ Qπ * y) (monus Pπ Qπ * H * D) ⋏
      lt (monus Pπ Qπ * D) (num 16 * monus Pπ Qπ * y) := by
  have hgap : Γ ⊢[PRAAx] le one (monus Pπ Qπ) := Common.one_le_monus_of_lt _ _ hπ
  refine .andI (Common.one_le_mul _ _ hgap hD)
    (.andI (by ipra_le 𝔞 (monus Pπ Qπ) * sl hhi) (by ipra_le 𝔞 (monus Pπ Qπ) * sl hlo + sl hgap))

/-- Cleared `3/4` quadratic cosine floor `1 - (a/b)^2 / 2 ≥ 3/4` whenever `|a/b| ≤ 5/8` (`8 a ≤ 5 b`). -/
theorem cosine_floor_three_quarters (a b : PTm n)
    (_hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le (num 8 * a) (num 5 * b)) :
    Γ ⊢[PRAAx] le (num 6 * b * b + num 4 * a * a) (num 8 * b * b) ⋏
      le (num 3 * (two * b * b)) (num 4 * monus (two * b * b) (a * a)) := by
  have g1 : Γ ⊢[PRAAx] le (num 6 * b * b + num 4 * a * a) (num 8 * b * b) := by
    apply Common.mul_cancel_le (Common.one_le_succ (num 15))
    ipra_le (8 * 𝔞 a + 5 * 𝔞 b) * sl hab + 7 * 𝔞 b * 𝔞 b
  refine .andI g1 ?_
  have hsq : Γ ⊢[PRAAx] le (a * a) (two * b * b) := by ipra_le sl g1 + 3 * 𝔞 a * 𝔞 a
  have heq := eq_add_of_le hsq
  ipra_le sl g1 with 4 * natEq heq

/-- Lower bound `L / (16 · 2π) - 2 < phaseIntervalCount D y Pπ Qπ L` when `y / D > 1 / 16`. -/
theorem phase_window_count_lower (D y Pπ Qπ L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one Pπ) (_hQ : Γ ⊢[PRAAx] le one Qπ)
    (hy : Γ ⊢[PRAAx] lt D (num 16 * y)) :
    Γ ⊢[PRAAx] lt (L * Qπ) (num 16 * Pπ * (phaseIntervalCount D y Pπ Qπ L + two)) := by
  let q := quo (L * y * Qπ) (D * Pπ)
  let K := phaseIntervalCount D y Pπ Qπ L + two
  have hDP := Common.pos_of_one_le (Common.one_le_mul _ _ hD hP)
  have hquo := Division.lt_mul_succ_quo (x := L * y * Qπ) hDP
  have hstep : Γ ⊢[PRAAx] le (succ q) K := by
    have hmon := Common.le_add_monus (Γ := Γ) q one
    change Γ ⊢[PRAAx] le (succ q) (monus q one + two)
    ipra_le sl hmon
  have hlt : Γ ⊢[PRAAx] lt (L * y * Qπ) (D * Pπ * K) :=
    lt_of_lt_of_le hquo (mul_le_mul_left (D * Pπ) hstep)
  ipra_cases (lt_or_le (L * Qπ) (num 16 * Pπ * K)) as [ok, bad] with [hlt, hy]
  · exact ok
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl hlt + 𝔞 Pπ * 𝔞 K * sl hy + 𝔞 y * sl bad + 𝔞 Pπ * 𝔞 K


end LeanProofs.IPRA.DiophantineNumberTheory.PrimePowerProximity
