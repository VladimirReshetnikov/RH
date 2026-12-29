import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCyclicImage
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Cocycle-free Voronoi annihilation at place `1` and prime-power cancellation

Uses `ZB.weighted` / `ZB.args` (`Foundations.SignedTupleSum`) with scale
`K := ZT.ofNat (imageScale N p e)` to eliminate `atOne`, `s`, `b`, `z`, `u`, `v`,
`r`, `t`, `gen`, and `prod` from `Voronoi.prime_annihilation` and
`Voronoi.term_of_generator`.

Main theorems:
- `unitDot_weighted_right`, `primeSum_weighted`, `primeZeros_weighted`,
  `twistCompatible_weighted`
- `prime_annihilation_at_one`, `term_mul_at_one_of_twistCompatible`
- `dvd_pw_cancel_of_not_dvd_pow`, `dvd_pw_cancel_of_lt_pow`, `dvd_pw_cancel_of_not_dvd`
- `dvd_term_of_twistCompatible_not_dvd`, `dvd_charge_of_twistCompatible_not_dvd`,
  `dvd_charge_pow_of_twistCompatible_not_dvd`
- `dvd_term_of_twistCompatible_lt_pow`, `dvd_charge_of_twistCompatible_lt_pow`
- `term_of_twistCompatible`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_scale zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open ModularArithmetic (twistRow twistCompatible subst_twistRow subst_twistCompatible)
open ModularArithmetic.ScalarCocycle (step)
open NewtonUnitMatrix (term charge factor_dvd_charge)
open SignedUnitPermutation (unitPart unitDot unit_part_at)
open VoronoiFactors (multiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Scaling `ZB` arrays inside `unitDot`, `primeZeros`, `twistCompatible`
-- ============================================================================

theorem subst_args {m k : ℕ} (σ : Fin m → PTm k) (K : ZT m) (y : PTm m) :
    Syn.subst σ (ZB.args K y) = ZB.args (K.subst σ) (Syn.subst σ y) := by
  simp only [ZB.args, ZT.subst, subst_pairT]

theorem dvd_zabs_scale_left {m : PTm n} (S : PTm n) {v : ZT n}
    (h : Γ ⊢[PRAAx] dvd m (zabs v)) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat S * v)) :=
  dvd_congr (zabs_scale S v).eqSymm
    (dvd_trans_all h (dvd_of_multiple (mul_comm S (zabs v))))

theorem unitDot_weighted_right (f x : ZB) (L a w : PTm n) (K : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (unitDot f x.weighted L a (ZB.args K w))
      (K * unitDot f x L a w) := by
  apply ZT.derive
  unfold unitDot ZB.dot
  rw [ZT.toZ_mul, ← ZB.weighted_sum]
  refine ZB.toZ_sum_congr _ _ _ _ L (.allI (.impI ?_))
  apply ZT.derive
  have hL : Syn.shift (pairT a (pairT L (ZB.args K w))) =
      pairT (Syn.shift a) (pairT (Syn.shift L) (ZB.args (K.subst fun i => var i.succ) (Syn.shift w))) := by
    simp only [Syn.shift, subst_pairT, subst_args]
  have hR : Syn.shift (ZB.args K (pairT a (pairT L w))) =
      ZB.args (K.subst fun i => var i.succ) (pairT (Syn.shift a) (pairT (Syn.shift L) (Syn.shift w))) := by
    simp only [Syn.shift, subst_args, subst_pairT]
  rw [hL, hR]
  have d1 := ZB.dot_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    f (unitPart x.weighted) (Syn.shift a)
    (pairT (Syn.shift L) (ZB.args (K.subst fun i => var i.succ) (Syn.shift w))) (var 0)
  have d2 := ZB.weighted_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    (ZB.dotBody f (unitPart x)) (K.subst fun i => var i.succ) (var 0)
    (pairT (Syn.shift a) (pairT (Syn.shift L) (Syn.shift w)))
  have d3 := ZB.dot_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    f (unitPart x) (Syn.shift a) (pairT (Syn.shift L) (Syn.shift w)) (var 0)
  have u1 := unit_part_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    x.weighted (Syn.shift L) (ZB.args (K.subst fun i => var i.succ) (Syn.shift w)) (var 0)
  have u2 := unit_part_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    x (Syn.shift L) (Syn.shift w) (var 0)
  have xw := ZB.weighted_at (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    x (K.subst fun i => var i.succ) (var 0) (Syn.shift w)
  have h1 := ZT.toZ_eq d1
  have h2 := ZT.toZ_eq d2
  have h3 := ZT.toZ_eq d3
  have hu1 := ZT.toZ_eq u1
  have hu2 := ZT.toZ_eq u2
  have hxw := ZT.toZ_eq xw
  simp only [ZT.toZ_mul] at h1 h2 h3 hu1 hu2 hxw
  rw [h1, h2, h3, hu1, hu2, hxw]
  ring

theorem primeSum_weighted (x : ZB) (q h t M j w : PTm n) (K : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (primeSum x.weighted q h t M j (ZB.args K w))
      (K * primeSum x q h t M j w) :=
  unitDot_weighted_right primeRows x M (primeData q h M j t) w K

theorem primeRowZeros_weighted {x : ZB} {q h M m j w S : PTm n}
    (hrow : Γ ⊢[PRAAx] primeRowZeros x q h M m j w) :
    Γ ⊢[PRAAx] primeRowZeros x.weighted q h M m j (ZB.args (ZT.ofNat S) w) := by
  unfold primeRowZeros
  ipra_enter [ht, ut] using [↓Gcd.subst_gcd, dvd, rem, subst_ap2, subst_zabs,
    subst_primeSum, subst_args, ZT.subst_ofNat]
  let Δ := (gcd (var 0) (Syn.shift M) ≐ one) :: lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have hr := (hrow.allOpen.wk2.impE ht).impE ut
  have hS := dvd_zabs_scale_left (Syn.shift S) hr
  have heq : Δ ⊢[PRAAx] ZT.eq
      (primeSum x.weighted (Syn.shift q) (Syn.shift h) (var 0) (Syn.shift M) (Syn.shift j)
        (ZB.args (ZT.ofNat (Syn.shift S)) (Syn.shift w)))
      (ZT.ofNat (Syn.shift S) *
        primeSum x (Syn.shift q) (Syn.shift h) (var 0) (Syn.shift M) (Syn.shift j) (Syn.shift w)) :=
    primeSum_weighted x (Syn.shift q) (Syn.shift h) (var 0) (Syn.shift M)
      (Syn.shift j) (Syn.shift w) (ZT.ofNat (Syn.shift S))
  exact dvd_congr (zabs_congr (ZT.toZ_eq heq)).eqSymm hS

theorem primeZeros_weighted {x : ZB} {q h M m c w S : PTm n}
    (tests : Γ ⊢[PRAAx] primeZeros x q h M m c w) :
    Γ ⊢[PRAAx] primeZeros x.weighted q h M m c (ZB.args (ZT.ofNat S) w) := by
  unfold primeZeros
  ipra_enter [hj, a, b] using [dvd, rem, subst_ap2, subst_primeRowZeros,
    subst_args, ZT.subst_ofNat]
  exact primeRowZeros_weighted (((tests.allOpen.wk3.impE hj).impE a).impE b)

theorem twistRow_weighted {x : ZB} {N m e w u S : PTm n}
    (hrow : Γ ⊢[PRAAx] twistRow x N m e w u) :
    Γ ⊢[PRAAx] twistRow x.weighted N m e (ZB.args (ZT.ofNat S) w) u := by
  have row := hrow.allOpen
  simp only [Syn.shift, PTm.subst_mul, rem, subst_ap2] at row
  unfold twistRow
  ipra_enter [hv, uv, same] using [↓Gcd.subst_gcd, dvd, rem, pw, subst_ap2,
    subst_zabs, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_args]
  let Δ :=
    (ap2 remF (var 0) (Syn.shift N) ≐ ap2 remF (Syn.shift u) (Syn.shift N)) ::
      (gcd (var 0) (Syn.shift N * Syn.shift m) ≐ one) ::
        lt (var 0) (Syn.shift N * Syn.shift m) :: Γ.map Fm.shift
  have hr := ((row.wk3.impE hv).impE uv).impE same
  have hS := dvd_zabs_scale_left (Syn.shift S) hr
  have h1 := ZB.weighted_at (Γ := Δ) x (ZT.ofNat (Syn.shift S)) (var 0) (Syn.shift w)
  have h2 := ZB.weighted_at (Γ := Δ) x (ZT.ofNat (Syn.shift S)) (Syn.shift u) (Syn.shift w)
  refine dvd_congr (zabs_congr ?_) hS
  have e1 := ZT.toZ_eq h1
  have e2 := ZT.toZ_eq h2
  simp only [Δ, ZT.toZ_sub, ZT.toZ_mul, Syn.shift, pw] at e1 e2 ⊢
  rw [e1, e2]
  ring

theorem twistCompatible_weighted {x : ZB} {N m e w S : PTm n}
    (hcompat : Γ ⊢[PRAAx] twistCompatible x N m e w) :
    Γ ⊢[PRAAx] twistCompatible x.weighted N m e (ZB.args (ZT.ofNat S) w) := by
  have rows := hcompat.allOpen
  simp only [Syn.shift, PTm.subst_mul] at rows
  unfold twistCompatible
  ipra_enter [hu, uu] using [↓Gcd.subst_gcd, subst_twistRow, subst_args,
    ZT.subst_ofNat]
  exact twistRow_weighted ((rows.wk2.impE hu).impE uu)

-- ============================================================================
-- Section 2: Cocycle-free annihilation directly at `x.val one w`
-- ============================================================================

/-- Direct annihilation of `annihilator N e * x.val one w` modulo `p^k` using only
`twistCompatible`, `odd`, and `primeZeros` — no `atOne`, no cocycle arrays `r, t`,
and no `gen`/`prod` parameters. -/
theorem prime_annihilation_at_one (x : ZB) (w k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * x.val one w)) := by
  let S := imageScale N p e
  let K := ZT.ofNat S
  let w' := ZB.args K w
  have scale : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.weighted.val one w' - K * x.val one w)) := by
    have h0 := ZB.weighted_at (Γ := Γ) x K one w
    have hz : ZT.toZ Γ (x.weighted.val one w' - K * x.val one w) = ZT.toZ Γ (ZT.ofNat zero) := by
      have e0 := ZT.toZ_eq h0
      simp only [ZT.toZ_sub, ZT.toZ_ofNat] at e0 ⊢
      rw [e0]
      simp
    exact dvd_congr (zabs_congr hz).eqSymm
      (dvd_congr (zabs_ofNat zero).eqSymm (dvd_of_multiple (k := zero) (mul_zero _).eqSymm))
  have odd' : Γ ⊢[PRAAx] dvd (pw p k)
      (zabs (x.weighted.val (monus (N * pw p k) one) w' + x.weighted.val one w')) := by
    have h1 := ZB.weighted_at (Γ := Γ) x K (monus (N * pw p k) one) w
    have h2 := ZB.weighted_at (Γ := Γ) x K one w
    refine dvd_congr (zabs_congr ?_) (dvd_zabs_scale_left S odd)
    have e1 := ZT.toZ_eq h1
    have e2 := ZT.toZ_eq h2
    simp only [ZT.toZ_add, ZT.toZ_mul] at e1 e2 ⊢
    rw [e1, e2]
    ring
  exact prime_annihilation x.weighted w' k large he hp hq hh level
    (twistCompatible_weighted compat) scale odd' (primeZeros_weighted tests)

/-- Direct annihilation of `term N e * x.val one w` modulo `p^k` using only
`twistCompatible`, `odd`, and `primeZeros`. -/
theorem term_mul_at_one_of_twistCompatible (x : ZB) (w k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (term N e) * x.val one w)) := by
  have hann := prime_annihilation_at_one x w k large he hp hq hh level compat odd tests
  have hsc := dvd_zabs_scale_left (Totient.phi N * two) hann
  refine dvd_congr (zabs_congr ?_) hsc
  ipra_lc -ZT.toZ Γ (x.val one w) * natEq (term_factor (Γ := Γ) N e)

-- ============================================================================
-- Section 3: Prime-power cancellation and direct `term` / `charge` divisibility
-- ============================================================================

/-- If `p^k ∣ m * a` and `p^(j+1) ∤ a` (for `a ≥ 1`, `p` prime), then `p^(k ∸ j) ∣ m`. -/
theorem dvd_pw_cancel_of_not_dvd_pow {p k j m a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hnd : Γ ⊢[PRAAx] neg (dvd (pw p (succ j)) a))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (m * a)) :
    Γ ⊢[PRAAx] dvd (pw p (monus k j)) m := by
  refine .orE (zero_or_succ m) ?_ ?_
  · have hz : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero := Prf.hyp0
    exact dvd_congr hz.eqSymm (dvd_of_multiple (k := zero) (mul_zero _).eqSymm)
  · let Δ := (m ≐ succ (pred m)) :: Γ
    have hm_pos : Δ ⊢[PRAAx] m ≐ succ (pred m) := Prf.hyp0
    have ha_pos : Δ ⊢[PRAAx] a ≐ succ (pred a) := Common.pos_of_one_le ha.wk
    have hm1 : Δ ⊢[PRAAx] le one m :=
      le_congr (.eqRefl one) hm_pos.eqSymm (Common.one_le_succ (pred m))
    have hma_pos : Δ ⊢[PRAAx] m * a ≐ succ (pred (m * a)) :=
      Common.pos_of_one_le (Common.one_le_mul m a hm1 ha.wk)
    have hval_k : Δ ⊢[PRAAx] le k (Valuation.val p (m * a)) :=
      ValuationAdd.le_val_of_dvd hp.andE₁.wk hma_pos hdvd.wk
    have hval_mul : Δ ⊢[PRAAx] Valuation.val p (m * a) ≐ Valuation.val p m + Valuation.val p a :=
      ValuationMul.val_mul hp.wk hm_pos ha_pos
    have hval_a_le : Δ ⊢[PRAAx] le (Valuation.val p a) j := by
      refine .orE (lt_or_le j (Valuation.val p a)) ?_ Prf.hyp0
      exact .botE _ (hnd.wk.wk.impE (ValuationAdd.dvd_of_le_val hp.andE₁.wk.wk Prf.hyp0))
    have hsum : Δ ⊢[PRAAx] le k (j + Valuation.val p m) :=
      le_trans (le_congr (.eqRefl k) (hval_mul.eqTrans (add_comm _ _)) hval_k)
        (Common.add_le_add hval_a_le (le_refl _))
    have hsub : Δ ⊢[PRAAx] le (monus k j) (Valuation.val p m) :=
      Order.monus_le_of_le_add hsum
    exact ValuationAdd.dvd_of_le_val hp.andE₁.wk hsub

/-- If `p^k ∣ m * a` and `1 ≤ a < p^(j+1)` (for `p` prime), then `p^(k ∸ j) ∣ m`. -/
theorem dvd_pw_cancel_of_lt_pow {p k j m a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hlt : Γ ⊢[PRAAx] lt a (pw p (succ j)))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (m * a)) :
    Γ ⊢[PRAAx] dvd (pw p (monus k j)) m := by
  refine dvd_pw_cancel_of_not_dvd_pow hp ha (.impI ?_) hdvd
  have hle : (dvd (pw p (succ j)) a :: Γ) ⊢[PRAAx] le (pw p (succ j)) a :=
    DiophantineNumberTheory.Coprime.dvd_le'
      (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) (succ j)))
      Prf.hyp0 (Common.pos_of_one_le ha.wk)
  exact lt_irrefl a _ (le_trans hlt.wk hle)

/-- If `p^k ∣ m * a` and `p ∤ a` (for `p` prime), then `p^k ∣ m`. -/
theorem dvd_pw_cancel_of_not_dvd {p k m a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hnd : Γ ⊢[PRAAx] neg (dvd p a))
    (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (m * a)) :
    Γ ⊢[PRAAx] dvd (pw p k) m :=
  Gcd.gauss (coprime_pow_left (gcd_prime hp hnd) k) (dvd_congr (mul_comm m a) hdvd)

/-- Direct `pw p k ∣ term N e` when `p ∤ zabs (x.val one w)`. -/
theorem dvd_term_of_twistCompatible_not_dvd (x : ZB) (w k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (x.val one w)))) :
    Γ ⊢[PRAAx] dvd (pw p k) (term N e) := by
  have hm := term_mul_at_one_of_twistCompatible x w k large he hp hq hh level compat odd tests
  exact dvd_pw_cancel_of_not_dvd hp hnd (dvd_congr (zabs_scale (term N e) (x.val one w)) hm)

/-- Direct powered divisibility `pw (pw p k) (pw (N + t_hor + 3) 20) ∣ charge N t_hor`
when `p ∤ zabs (x.val one w)`. -/
theorem dvd_charge_pow_of_twistCompatible_not_dvd (x : ZB) (w k : PTm n) {N e t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (x.val one w)))) :
    Γ ⊢[PRAAx] dvd (pw (pw p k) (pw (N + t_hor + num 3) (num 20))) (charge N t_hor) :=
  dvd_trans_all
    (Common.pw_dvd_of_dvd (pw (N + t_hor + num 3) (num 20))
      (dvd_term_of_twistCompatible_not_dvd x w k large he hp hq hh level compat odd tests hnd))
    (factor_dvd_charge N he het)

/-- Direct `pw p k ∣ charge N t_hor` when `p ∤ zabs (x.val one w)`. -/
theorem dvd_charge_of_twistCompatible_not_dvd (x : ZB) (w k : PTm n) {N e t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (x.val one w)))) :
    Γ ⊢[PRAAx] dvd (pw p k) (charge N t_hor) := by
  let K := pw (N + t_hor + num 3) (num 20)
  have hK1 : Γ ⊢[PRAAx] le one K :=
    pw_one_le (le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)) (le_add_left (num 3) (N + t_hor)))
      (num 20)
  have hKpos : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK1
  have hm_pow : Γ ⊢[PRAAx] dvd (pw p k) (pw (pw p k) K) :=
    dvd_of_multiple (k := pw (pw p k) (pred K))
      ((congrAp2 powF hKpos (.eqRefl _)).eqTrans
        ((pw_succ (pw p k) (pred K)).eqTrans (mul_comm _ _)))
  exact dvd_trans_all hm_pow
    (dvd_charge_pow_of_twistCompatible_not_dvd x w k large he het hp hq hh level compat odd tests hnd)

/-- Direct `pw p (monus k j) ∣ term N e` when `1 ≤ zabs (x.val one w) < p^(j+1)`. -/
theorem dvd_term_of_twistCompatible_lt_pow (x : ZB) (w k j : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hpos : Γ ⊢[PRAAx] le one (zabs (x.val one w)))
    (hlt : Γ ⊢[PRAAx] lt (zabs (x.val one w)) (pw p (succ j))) :
    Γ ⊢[PRAAx] dvd (pw p (monus k j)) (term N e) := by
  have hm := term_mul_at_one_of_twistCompatible x w k large he hp hq hh level compat odd tests
  exact dvd_pw_cancel_of_lt_pow hp hpos hlt (dvd_congr (zabs_scale (term N e) (x.val one w)) hm)

/-- Direct `pw p (monus k j) ∣ charge N t_hor` when `1 ≤ zabs (x.val one w) < p^(j+1)`. -/
theorem dvd_charge_of_twistCompatible_lt_pow (x : ZB) (w k j : PTm n) {N e t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hpos : Γ ⊢[PRAAx] le one (zabs (x.val one w)))
    (hlt : Γ ⊢[PRAAx] lt (zabs (x.val one w)) (pw p (succ j))) :
    Γ ⊢[PRAAx] dvd (pw p (monus k j)) (charge N t_hor) := by
  let K := pw (N + t_hor + num 3) (num 20)
  have hK1 : Γ ⊢[PRAAx] le one K :=
    pw_one_le (le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)) (le_add_left (num 3) (N + t_hor)))
      (num 20)
  have hKpos : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK1
  have hm_pow : Γ ⊢[PRAAx] dvd (pw p (monus k j)) (pw (pw p (monus k j)) K) :=
    dvd_of_multiple (k := pw (pw p (monus k j)) (pred K))
      ((congrAp2 powF hKpos (.eqRefl _)).eqTrans
        ((pw_succ (pw p (monus k j)) (pred K)).eqTrans (mul_comm _ _)))
  exact dvd_trans_all hm_pow
    (dvd_trans_all
      (Common.pw_dvd_of_dvd K
        (dvd_term_of_twistCompatible_lt_pow x w k j large he hp hq hh level compat odd tests hpos hlt))
      (factor_dvd_charge N he het))

/-- Cocycle-free generalization of `Voronoi.term_of_generator`, taking
`twistCompatible` directly instead of `ScalarCocycle.conjugates`. -/
theorem term_of_twistCompatible (x : ZB) (w k : PTm n) {N e p q h : PTm n} {z u v s b : ZT n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (compat : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (atOne : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val one w - ZT.ofNat (imageScale N p e) * s)))
    (atNeg : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N * pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (gen : Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (imageScale N p e) * z -
      b * (ZT.ofNat (imageScale N p e) * s))))
    (prod : Γ ⊢[PRAAx] step (pw p k) one z u v)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (v + u))) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (term N e) * u)) := by
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have kill := prime_annihilation x w k large he hp hq hh level compat atOne atNeg tests
  exact commutator (DiophantineNumberTheory.SignedDivisibility.cyclic_image hm
    (image_scale_dvd N p e) gen kill)
    (ModularArithmetic.ScalarCocycle.difference prod) odd

#print axioms subst_args
#print axioms dvd_zabs_scale_left
#print axioms unitDot_weighted_right
#print axioms primeSum_weighted
#print axioms primeRowZeros_weighted
#print axioms primeZeros_weighted
#print axioms twistRow_weighted
#print axioms twistCompatible_weighted
#print axioms prime_annihilation_at_one
#print axioms term_mul_at_one_of_twistCompatible
#print axioms dvd_pw_cancel_of_not_dvd_pow
#print axioms dvd_pw_cancel_of_lt_pow
#print axioms dvd_pw_cancel_of_not_dvd
#print axioms dvd_term_of_twistCompatible_not_dvd
#print axioms dvd_charge_pow_of_twistCompatible_not_dvd
#print axioms dvd_charge_of_twistCompatible_not_dvd
#print axioms dvd_term_of_twistCompatible_lt_pow
#print axioms dvd_charge_of_twistCompatible_lt_pow
#print axioms term_of_twistCompatible

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
