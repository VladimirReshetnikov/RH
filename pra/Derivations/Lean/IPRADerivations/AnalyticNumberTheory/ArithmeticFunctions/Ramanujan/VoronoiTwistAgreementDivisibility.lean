import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistCompatibleImage
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistEndpoints

/-! # Twist-agreement converse, base-level parity transfer, and odd-power divisibility

Supplies the converse to `VoronoiTwistEndpoints.descended_agreement`: whenever
`x` satisfies `twistAgreement x y N m e w z` (i.e. `x(u) ≡ u^e y(u mod N) (mod m)`
on every unit `u < N * m`), both `twistCompatible` and the endpoint parity test
reduce directly to the base array `y` at level `N`.

Theorems:
1. `twistRow_of_twistAgreement`, `twistCompatible_of_twistAgreement`.
2. `odd_of_twistAgreement`, `parity_of_twistAgreement_odd`,
   `odd_iff_of_twistAgreement`, `not_dvd_x_one_of_twistAgreement`.
3. `term_mul_at_one_of_twistAgreement`, `term_mul_y_one_of_twistAgreement`,
   `dvd_term_of_twistAgreement_not_dvd`, `dvd_charge_of_twistAgreement_not_dvd`.
4. Odd-exponent power-twist specialization (`constSignedZB`, `sign_even_exp`,
   `sign_odd_exp`, `dvd_term_of_odd_power_congr`, `dvd_charge_of_odd_power_congr`)
   requiring zero `compat` and zero `odd` hypotheses.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (twistRow twistCompatible subst_twistRow)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term charge)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_zero sign_succ sign_sq)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_ofNat subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Converse `twistAgreement → twistCompatible`
-- ============================================================================

/-- Any single `twistRow` follows from `twistAgreement`. -/
theorem twistRow_of_twistAgreement {x y : ZB} {N m e w z u : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (hu : Γ ⊢[PRAAx] lt u (N * m)) (uu : Γ ⊢[PRAAx] gcd u (N * m) ≐ one) :
    Γ ⊢[PRAAx] twistRow x N m e w u := by
  have ag := agree.allOpen
  simp only [Syn.shift, PTm.subst_mul, rem, pw] at ag
  have hu_eq : Γ ⊢[PRAAx] dvd m
      (zabs (ZT.ofNat (pw u e) * y.val (rem u N) z - x.val u w)) :=
    twist_at x y e w z agree hu uu
  unfold twistRow
  ipra_enter [hv, uv, same] with [hm, hu_eq] using [↓Gcd.subst_gcd, dvd, rem, pw, subst_ap2,
    ↓subst_zabs, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val]
  have hv_eq := (ag.wk3.impE hv).impE uv
  have hu' := dvd_signed_mul (Syn.shift m) _ (ZT.ofNat (pw (var 0) (Syn.shift e))) hm hu_eq
  have hv' := dvd_signed_mul (Syn.shift m) _ (-ZT.ofNat (ap2 powF (Syn.shift e) (Syn.shift u))) hm hv_eq
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm) hu' hv')
  have hyeq := ZB.toZ_val_congr y same (.eqRefl (Syn.shift z))
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_neg, Syn.shift, pw] at hyeq ⊢
  rw [hyeq]
  ring

/-- `twistAgreement` implies full `twistCompatible` on level `N * m`. -/
theorem twistCompatible_of_twistAgreement {x y : ZB} {N m e w z : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z) :
    Γ ⊢[PRAAx] twistCompatible x N m e w := by
  unfold twistCompatible
  ipra_enter [hu, uu] with [hm, agree] using [↓Gcd.subst_gcd, subst_twistRow, subst_twistAgreement]
  exact twistRow_of_twistAgreement hm agree hu uu

-- ============================================================================
-- Section 2: Base-level parity transfer and unit non-divisibility
-- ============================================================================

/-- Reduce the endpoint oddness condition at `N * m - 1` and `1` to base level `N`. -/
theorem odd_of_twistAgreement {x y : ZB} {N m e w z : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (hpar : Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z + sign e * y.val one z))) :
    Γ ⊢[PRAAx] dvd m (zabs (x.val (monus (N * m) one) w + x.val one w)) := by
  have hpos := Common.pos_of_one_le hm
  have hi := twist_at_one x y e w z hn hm agree
  have lo := twist_at_minus_one x y e w z hn hm agree
  have s1 := dvd_signed_mul m _ (-sign e) hm lo
  have s2 := dvd_signed_mul m _ (sign e) hm hpar
  have s3 := dvd_signed_mul m _ (-ZT.ofNat one) hm hi
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add hpos (dvd_zabs_add hpos s1 s2) s3)
  ipra_lc (ZT.toZ Γ (x.val (monus (N * m) one) w) + ZT.toZ Γ (y.val one z)) * ZT.toZ_eq (sign_sq e)

/-- Forward direction for arbitrary `m ≥ 1` (generalizing `VoronoiCompatibleDetection.first_level`). -/
theorem parity_of_twistAgreement_odd {x y : ZB} {N m e w z : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (hodd : Γ ⊢[PRAAx] dvd m (zabs (x.val (monus (N * m) one) w + x.val one w))) :
    Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z + sign e * y.val one z)) := by
  have hpos := Common.pos_of_one_le hm
  have hi := twist_at_one x y e w z hn hm agree
  have lo := twist_at_minus_one x y e w z hn hm agree
  have s1 := dvd_signed_mul m _ (sign e) hm (dvd_zabs_add hpos hodd hi)
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add hpos lo s1)
  ipra_lc

/-- Exact equivalence of endpoint oddness on `x` (at `N * m`) and twisted parity on `y` (at `N`). -/
theorem odd_iff_of_twistAgreement {x y : ZB} {N m e w z : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z) :
    (Γ ⊢[PRAAx] dvd m (zabs (x.val (monus (N * m) one) w + x.val one w))) ↔
      (Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z + sign e * y.val one z))) :=
  ⟨parity_of_twistAgreement_odd hn hm agree, odd_of_twistAgreement hn hm agree⟩

/-- Transfer `p ∤ |y(1)|` to `p ∤ |x(1)|` whenever `1 ≤ k` and `twistAgreement` holds mod `p^k`. -/
theorem not_dvd_x_one_of_twistAgreement {x y : ZB} {N e p k w z : PTm n}
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (y.val one z)))) :
    Γ ⊢[PRAAx] neg (dvd p (zabs (x.val one w))) := by
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have hp_dvd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_of_multiple (k := pw p (pred k))
      ((congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans
        ((pw_succ p (pred k)).eqTrans (mul_comm _ _)))
  have hdiff : Γ ⊢[PRAAx] dvd p (zabs (y.val one z - x.val one w)) :=
    dvd_trans_all hp_dvd (twist_at_one x y e w z hn hm agree)
  refine .impI ?_
  have hy_dvd : (dvd p (zabs (x.val one w)) :: Γ) ⊢[PRAAx] dvd p (zabs (y.val one z)) := by
    refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_two_le hp.andE₁.wk) hdiff.wk Prf.hyp0)
    ipra_lc
  exact hnd.wk.impE hy_dvd

-- ============================================================================
-- Section 3: Direct `term` / `charge` divisibility from `twistAgreement`
-- ============================================================================

/-- Annihilate `term N e * x.val one w` modulo `p^k` directly from `twistAgreement`
and base-level parity on `y`. -/
theorem term_mul_at_one_of_twistAgreement (x y : ZB) (w z k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (term N e) * x.val one w)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le!) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact term_mul_at_one_of_twistCompatible x w k large he hp hq hh level
    (twistCompatible_of_twistAgreement hm agree)
    (odd_of_twistAgreement hn hm agree hpar)
    tests

/-- Annihilate `term N e * y.val one z` modulo `p^k` directly from `twistAgreement`
and base-level parity on `y`. -/
theorem term_mul_y_one_of_twistAgreement (x y : ZB) (w z k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (term N e) * y.val one z)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le!) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have hx := term_mul_at_one_of_twistAgreement x y w z k large he hp hq hh level agree hpar tests
  have hd := dvd_signed_mul (pw p k) _ (ZT.ofNat (term N e)) hm (twist_at_one x y e w z hn hm agree)
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm) hd hx)
  ipra_lc

/-- Direct `pw p k ∣ term N e` from `twistAgreement`, base-level parity on `y`,
and `p ∤ |y(1)|` (for `k ≥ 1`). -/
theorem dvd_term_of_twistAgreement_not_dvd (x y : ZB) (w z k : PTm n) {N e p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (y.val one z)))) :
    Γ ⊢[PRAAx] dvd (pw p k) (term N e) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le!) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact dvd_term_of_twistCompatible_not_dvd x w k large he hp hq hh level
    (twistCompatible_of_twistAgreement hm agree)
    (odd_of_twistAgreement hn hm agree hpar)
    tests
    (not_dvd_x_one_of_twistAgreement hn hp hk agree hnd)

/-- Direct `pw p k ∣ charge N t_hor` from `twistAgreement`, base-level parity on `y`,
and `p ∤ |y(1)|` (for `k ≥ 1`). -/
theorem dvd_charge_of_twistAgreement_not_dvd (x y : ZB) (w z k : PTm n) {N e t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hpar : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs (y.val one z)))) :
    Γ ⊢[PRAAx] dvd (pw p k) (charge N t_hor) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le!) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact dvd_charge_of_twistCompatible_not_dvd x w k large he het hp hq hh level
    (twistCompatible_of_twistAgreement hm agree)
    (odd_of_twistAgreement hn hm agree hpar)
    tests
    (not_dvd_x_one_of_twistAgreement hn hp hk agree hnd)

-- ============================================================================
-- Section 4: Pure odd-exponent power-twist specialization
-- ============================================================================

/-- Constant signed body reading `⟨fstT z, sndT z⟩` at every index. -/
def constSignedZB : ZB :=
  ⟨fstT (var 1), sndT (var 1)⟩

theorem constSignedZB_val (i : PTm n) (c : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (constSignedZB.val i (pairT c.pos c.neg)) c := by
  simp only [constSignedZB, ZB.val, inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
  ipra_lc natEq (fst_pair c.pos c.neg) - natEq (snd_pair c.pos c.neg)

private theorem congrSubstSign {m : ℕ} {Δ : List (Fm PTm m)} {a b : PTm m}
    (h : Δ ⊢[PRAAx] a ≐ b) : Δ ⊢[PRAAx] ZT.eq (sign a) (sign b) :=
  eqSubst1_of_eq (src := ZT.eq (sign a) (sign a)) (dst := ZT.eq (sign a) (sign b))
    (ZT.eq (sign (Syn.shift a)) (sign (var 0)))
    (by simp only [ZT.subst_eq, subst_sign, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    (by simp only [ZT.subst_eq, subst_sign, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    h (ZT.eq_refl _)

theorem sign_even_exp (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign (two * j)) (ZT.ofNat one) := by
  ipra_induct j (by trivial) using [subst_sign, PTm.subst_mul, ZT.subst_ofNat, two, one]
  · ipra_lc ZT.toZ_eq (congrSubstSign (mul_zero two)) + ZT.toZ_eq (sign_zero (Γ := Γ))
  · ipra_step [ih] using [subst_sign, PTm.subst_mul, ZT.subst_ofNat, two, one]
    ipra_scope i _ Δ
    have hstep : Δ ⊢[PRAAx] two * succ i ≐ succ (succ (two * i)) := by ipra_ring
    ipra_lc ZT.toZ_eq (congrSubstSign hstep) + ZT.toZ_eq (sign_succ (succ (two * i))) -
      ZT.toZ_eq (sign_succ (two * i)) + ZT.toZ_eq ih

theorem sign_odd_exp (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign (two * j + one)) (-ZT.ofNat one) := by
  have hev := sign_even_exp (Γ := Γ) j
  have hs : Γ ⊢[PRAAx] two * j + one ≐ succ (two * j) := (succ_eq_add_one _).eqSymm
  have h1 := congrSubstSign hs
  ipra_lc ZT.toZ_eq h1 + ZT.toZ_eq (sign_succ (two * j)) - ZT.toZ_eq hev

/-- Helper converting odd-exponent constant congruence to `twistAgreement`, base-level parity,
and `p ∤ |y(1)|` on `constSignedZB`. -/
private theorem odd_power_agree_par_nd (x : ZB) (w k j : PTm n) (c : ZT n) {N p : PTm n}
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs c))) :
    (Γ ⊢[PRAAx] twistAgreement x constSignedZB N (pw p k) (two * j + one) w (pairT c.pos c.neg)) ∧
    (Γ ⊢[PRAAx] dvd (pw p k) (zabs (constSignedZB.val (monus N one) (pairT c.pos c.neg) +
      sign (two * j + one) * constSignedZB.val one (pairT c.pos c.neg)))) ∧
    (Γ ⊢[PRAAx] neg (dvd p (zabs (constSignedZB.val one (pairT c.pos c.neg))))) := by
  let e := two * j + one
  let z := pairT c.pos c.neg
  have agree : Γ ⊢[PRAAx] twistAgreement x constSignedZB N (pw p k) e w z := by
    unfold twistAgreement
    ipra_enter [hu, uu] using [↓Gcd.subst_gcd, dvd, pw, subst_ap2, ZB.subst_val]
    have hc' : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (N * pw p k)) ⟶
        (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
        dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift e)) *
          ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w))) := by
      simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, ↓Gcd.subst_gcd, dvd, pw,
        subst_ap2, subst_zabs, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val,
        Syn.shift, PTm.subst_mul, Syn.subst_var, Syn.subst_inst_shift] using hcongr.allOpen
    simp only [Syn.shift, PTm.subst_mul, pw, subst_ap2] at hc'
    have hraw := (hc'.wk.wk.impE hu).impE uu
    refine dvd_congr (zabs_congr ?_) hraw
    have hsz : Syn.subst (fun i => var i.succ) z = pairT (Syn.shift c.pos) (Syn.shift c.neg) := by
      simp only [z, Syn.shift, pairT, PTm.subst_add, PTm.subst_mul]
    rw [hsz]
    simp only [ZT.toZ_sub, ZT.toZ_mul]
    exact (congrArg (fun t => ZT.toZ _ (ZT.ofNat (ap2 powF (Syn.shift e) (var 0))) * t -
      ZT.toZ _ (x.val (var 0) (Syn.shift w)))
      (ZT.toZ_eq (constSignedZB_val (rem (var 0) (Syn.shift N))
        (⟨Syn.shift c.pos, Syn.shift c.neg⟩ : ZT (n + 1))))).symm
  have hpar : Γ ⊢[PRAAx] dvd (pw p k)
      (zabs (constSignedZB.val (monus N one) z + sign e * constSignedZB.val one z)) := by
    have hz0 : ZT.toZ Γ (constSignedZB.val (monus N one) z + sign e * constSignedZB.val one z) =
        ZT.toZ Γ (ZT.ofNat zero) := by
      ipra_lc ZT.toZ_eq (constSignedZB_val (monus N one) c) +
        ZT.toZ Γ (sign e) * ZT.toZ_eq (constSignedZB_val one c) +
        ZT.toZ Γ c * ZT.toZ_eq (sign_odd_exp j)
    exact dvd_congr ((zabs_congr hz0).eqTrans (zabs_ofNat zero)).eqSymm
      (dvd_of_multiple (k := zero) (mul_zero _).eqSymm)
  have hnd' : Γ ⊢[PRAAx] neg (dvd p (zabs (constSignedZB.val one z))) :=
    .impI (hnd.wk.impE (dvd_congr (zabs_congr (ZT.toZ_eq (constSignedZB_val one c).wk)) Prf.hyp0))
  exact ⟨agree, hpar, hnd'⟩

/-- If `x(u) ≡ u^(2j+1) * c (mod p^k)` on all units `u < N * p^k`, `p ∤ |c|`, and `primeZeros`
holds, then `p^k ∣ term N (2j+1)` with zero `compat` and zero `odd` hypotheses. -/
theorem dvd_term_of_odd_power_congr (x : ZB) (w k j : PTm n) (c : ZT n) {N p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs c))) :
    Γ ⊢[PRAAx] dvd (pw p k) (term N (two * j + one)) := by
  have ⟨agree, hpar, hnd'⟩ := odd_power_agree_par_nd x w k j c hcongr hnd
  exact dvd_term_of_twistAgreement_not_dvd x constSignedZB w (pairT c.pos c.neg) k
    large (le_add_left one (two * j)) hp hk hq hh level agree hpar tests hnd'

/-- If `x(u) ≡ u^(2j+1) * c (mod p^k)` on all units `u < N * p^k`, `p ∤ |c|`, `2j+1 < t_hor`,
and `primeZeros` holds, then `p^k ∣ charge N t_hor` with zero `compat` and zero `odd` hypotheses. -/
theorem dvd_charge_of_odd_power_congr (x : ZB) (w k j : PTm n) (c : ZT n) {N t_hor p q h : PTm n}
    (large : Γ ⊢[PRAAx] le (num 6) N) (het : Γ ⊢[PRAAx] lt (two * j + one) t_hor)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h * (N * pw p k))
    (hcongr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N * pw p k)) ⟶
      (gcd (var 0) (Syn.shift (N * pw p k)) ≐ one) ⟶
      dvd (Syn.shift (pw p k)) (zabs (ZT.ofNat (pw (var 0) (Syn.shift (two * j + one))) *
        ⟨Syn.shift c.pos, Syn.shift c.neg⟩ - x.val (var 0) (Syn.shift w)))))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N * pw p k) (pw p k) (multiplier N p) w)
    (hnd : Γ ⊢[PRAAx] neg (dvd p (zabs c))) :
    Γ ⊢[PRAAx] dvd (pw p k) (charge N t_hor) := by
  have ⟨agree, hpar, hnd'⟩ := odd_power_agree_par_nd x w k j c hcongr hnd
  exact dvd_charge_of_twistAgreement_not_dvd x constSignedZB w (pairT c.pos c.neg) k
    large (le_add_left one (two * j)) het hp hk hq hh level agree hpar tests hnd'

#print axioms twistRow_of_twistAgreement
#print axioms twistCompatible_of_twistAgreement
#print axioms odd_of_twistAgreement
#print axioms parity_of_twistAgreement_odd
#print axioms odd_iff_of_twistAgreement
#print axioms not_dvd_x_one_of_twistAgreement
#print axioms term_mul_at_one_of_twistAgreement
#print axioms term_mul_y_one_of_twistAgreement
#print axioms dvd_term_of_twistAgreement_not_dvd
#print axioms dvd_charge_of_twistAgreement_not_dvd
#print axioms constSignedZB_val
#print axioms sign_even_exp
#print axioms sign_odd_exp
#print axioms dvd_term_of_odd_power_congr
#print axioms dvd_charge_of_odd_power_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
