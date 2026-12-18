import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ComplementaryDivisors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumSplit
import IPRADerivations.DiophantineNumberTheory.LinearCongruence

/-! # Shifted common-multiple counts and cyclic sum reindexing in one period

For `P = a · x = b · y > 0` and any residue shift `c`, count the indices
`u < P` with `a ∣ u` and `b ∣ (c − u) mod P`:

* `modSub P c u`: cyclic subtraction `(c + (P − u mod P)) mod P`;
* `sum_rotate`: invariance of bounded sums on `[0, P)` under
  cyclic translation `w ↦ (k + w) mod P`;
* `shifted_count_eq`: the number of `u < P` with `a ∣ u` and `b ∣ modSub P c u`
  equals `count P a b · [gcd(a, b) ∣ c]`;
* `shifted_duality`: scaling by `x · y` gives
  `x · y · shiftedCount P c x y ≐ P · amount (gcd x y) c`. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors

open_ipra exports
open ComplementaryDivisors (count both both_at count_eq duality)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (amount subst_amount)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence (congruence_solvable)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Cyclic subtraction modulo `P` -/

def modSub (P c u : PTm n) : PTm n := rem (c + monus P (rem u P)) P

ipra_subst modSub

theorem rem_cancel_left {m c a b : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (h : Γ ⊢[PRAAx] rem (c + a) m ≐ rem (c + b) m) : Γ ⊢[PRAAx] rem a m ≐ rem b m := by
  have d1 := natEq (Prf.andE₁ (dm hm (c + a)))
  have d2 := natEq (Prf.andE₁ (dm hm (c + b)))
  have e : Γ ⊢[PRAAx] m * quo (c + b) m + a ≐ m * quo (c + a) m + b := by
    ipra_lc d1 - d2 + natEq h
  exact (rem_add_mul hm (quo (c + b) m) a).eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul hm (quo (c + a) m) b))

theorem rem_idem {m x : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] rem (rem x m) m ≐ rem x m :=
  (Division.div_mod_of_lt hm (dm hm x).andE₂).andE₂

theorem modSub_lt {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c u : PTm n) :
    Γ ⊢[PRAAx] lt (modSub P c u) P :=
  (dm hp _).andE₂

theorem rem_add_modSub {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c u : PTm n) :
    Γ ⊢[PRAAx] rem (u + modSub P c u) P ≐ rem c P := by
  let r := rem u P
  have hr : Γ ⊢[PRAAx] P ≐ r + monus P r := eq_add_of_le (le_of_lt (dm hp u).andE₂)
  have e : Γ ⊢[PRAAx] r + (c + monus P r) ≐ P * one + c := by
    ipra_lc -natEq hr
  exact (rem_add_congr hp (rem_idem hp).eqSymm (rem_idem hp)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul hp one c))

theorem modSub_mod_left {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c u : PTm n) :
    Γ ⊢[PRAAx] modSub P (rem c P) u ≐ modSub P c u :=
  rem_add_congr hp (rem_idem hp) (.eqRefl _)

theorem modSub_mod_right {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c u : PTm n) :
    Γ ⊢[PRAAx] modSub P c (rem u P) ≐ modSub P c u :=
  congrAp2 remF (congrAdd (.eqRefl _) (congrMonus (.eqRefl _) (rem_idem hp))) (.eqRefl _)

theorem modSub_rotate {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c k w : PTm n) :
    Γ ⊢[PRAAx] modSub P c (rem (k + w) P) ≐ modSub P (modSub P c k) w := by
  have lhs_lt := modSub_lt hp c (rem (k + w) P)
  have rhs_lt := modSub_lt hp (modSub P c k) w
  have h1 : Γ ⊢[PRAAx] rem ((k + w) + modSub P c (rem (k + w) P)) P ≐ rem c P :=
    (rem_add_congr hp (rem_idem hp).eqSymm (.eqRefl _)).eqTrans (rem_add_modSub hp c (rem (k + w) P))
  have h2 : Γ ⊢[PRAAx] rem ((k + w) + modSub P (modSub P c k) w) P ≐ rem c P :=
    (congrAp2 remF (add_assoc k w _) (.eqRefl _)).eqTrans
      ((rem_add_congr hp (.eqRefl _) (rem_add_modSub hp (modSub P c k) w)).eqTrans
        (rem_add_modSub hp c k))
  have hrem := rem_cancel_left hp (h1.eqTrans h2.eqSymm)
  exact (Division.div_mod_of_lt hp lhs_lt).andE₂.eqSymm.eqTrans
    (hrem.eqTrans (Division.div_mod_of_lt hp rhs_lt).andE₂)

theorem modSub_add_cancel {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (k w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w P) :
    Γ ⊢[PRAAx] modSub P (rem (k + w) P) k ≐ w := by
  have h1 := rem_add_modSub hp (rem (k + w) P) k
  have h2 : Γ ⊢[PRAAx] rem (rem (k + w) P) P ≐ rem (k + w) P := rem_idem hp
  have hrem := rem_cancel_left hp (h1.eqTrans h2)
  exact (Division.div_mod_of_lt hp (modSub_lt hp _ k)).andE₂.eqSymm.eqTrans
    (hrem.eqTrans (Division.div_mod_of_lt hp hw).andE₂)

/-! ## Cyclic translation of bounded sums via cut-point splitting -/

/-- Reindex a bounded sum on `[0, P)` by cyclic translation `u ↦ (k + u) mod P`. -/
theorem sum_rotate (f : PTm 2) {P : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (k x : PTm n) :
    let rotBody : PTm 2 := Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] f
    Γ ⊢[PRAAx] ap2 (sumF rotBody) P (pairT k (pairT P x)) ≐ ap2 (sumF f) P x := by
  intro rotBody
  let r := rem k P
  let q := monus P r
  let z := pairT k (pairT P x)
  have hrlt : Γ ⊢[PRAAx] lt r P := (dm hp k).andE₂
  have hrq : Γ ⊢[PRAAx] P ≐ r + q := eq_add_of_le (le_of_lt hrlt)
  have hqr : Γ ⊢[PRAAx] P ≐ q + r := hrq.eqTrans (add_comm r q)
  have lhs_split : Γ ⊢[PRAAx] ap2 (sumF rotBody) P z ≐
      ap2 (sumF rotBody) q z + ap2 (sumF (offB rotBody)) r (pairT q z) :=
    (congrAp2 (sumF rotBody) hqr (.eqRefl z)).eqTrans (sum_split rotBody q r z)
  have rhs_split : Γ ⊢[PRAAx] ap2 (sumF f) P x ≐
      ap2 (sumF f) r x + ap2 (sumF (offB f)) q (pairT r x) :=
    (congrAp2 (sumF f) hrq (.eqRefl x)).eqTrans (sum_split f r q x)
  have part1 : Γ ⊢[PRAAx] ap2 (sumF rotBody) q z ≐ ap2 (sumF (offB f)) q (pairT r x) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hu] with [hp, hrq] using [z, r, q, rem, subst_ap2]
    have eq_rot : ∀ a : PTm (n + 1), ∀ b : PTm (n + 1),
        inst2 rotBody a b = inst2 f (rem (fstT b + a) (fstT (sndT b))) (sndT (sndT b)) := by
      intro a b
      simp only [rotBody, inst2, Syn.subst_subst]
      congr 1; funext j; fin_cases j <;> simp
    rw [eq_rot]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    dsimp only [rem] at *
    have hlt_ru : _ ⊢[PRAAx] lt (ap2 remF (S k) (S P) + u) (S P) :=
      le_of_eq_add (d := monus (monus (S P) (ap2 remF (S k) (S P))) (succ u))
        (by ipra_lc natEq hrq + natEq (eq_add_of_le hu) + natEq (add_succ (ap2 remF (S k) (S P)) u))
    have hrem :=
      (congrAp2 remF
        (congrAdd (fst_pair (S k) (pairT (S P) (S x))) (.eqRefl u))
        ((congrFst (snd_pair (S k) (pairT (S P) (S x)))).eqTrans (fst_pair (S P) (S x)))).eqTrans
        ((rem_add_congr hp (rem_idem hp).eqSymm (.eqRefl _)).eqTrans
          (Division.div_mod_of_lt hp hlt_ru).andE₂)
    exact (congrInst2 f hrem
      ((congrSnd (snd_pair (S k) (pairT (S P) (S x)))).eqTrans (snd_pair (S P) (S x)))).eqTrans
      (inst2_offB_pair f u (rem (S k) (S P)) (S x)).eqSymm
  have part2 : Γ ⊢[PRAAx] ap2 (sumF (offB rotBody)) r (pairT q z) ≐ ap2 (sumF f) r x := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hv] with [hp, hrlt, hrq] using [z, r, q, rem, subst_ap2]
    have eq_rot : ∀ a : PTm (n + 1), ∀ b : PTm (n + 1),
        inst2 rotBody a b = inst2 f (rem (fstT b + a) (fstT (sndT b))) (sndT (sndT b)) := by
      intro a b
      simp only [rotBody, inst2, Syn.subst_subst]
      congr 1; funext j; fin_cases j <;> simp
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let v : PTm (n + 1) := var 0
    dsimp only [rem] at *
    let qs := monus (S P) (ap2 remF (S k) (S P))
    let zs := pairT (S k) (pairT (S P) (S x))
    have hvP := le_trans hv (le_of_lt hrlt)
    have hrem :=
      (congrAp2 remF
        (congrAdd (fst_pair (S k) (pairT (S P) (S x))) (.eqRefl (qs + v)))
        ((congrFst (snd_pair (S k) (pairT (S P) (S x)))).eqTrans (fst_pair (S P) (S x)))).eqTrans
        ((rem_add_congr hp (rem_idem hp).eqSymm (.eqRefl _)).eqTrans
          ((congrAp2 remF (show _ ⊢[PRAAx] ap2 remF (S k) (S P) + (qs + v) ≐ S P * one + v by ipra_lc -natEq hrq)
            (.eqRefl (S P))).eqTrans
            ((rem_add_mul hp one v).eqTrans (Division.div_mod_of_lt hp hvP).andE₂)))
    refine (inst2_offB_pair rotBody v qs zs).eqTrans ?_
    rw [eq_rot]
    exact congrInst2 f hrem
      ((congrSnd (snd_pair (S k) (pairT (S P) (S x)))).eqTrans (snd_pair (S P) (S x)))
  exact lhs_split.eqTrans ((congrAdd part1 part2).eqTrans ((add_comm _ _).eqTrans rhs_split.eqSymm))

/-! ## Shifted common-multiple counts -/

def shiftedBoth : PTm 2 :=
  eqb (rem (var 0) (fstT (sndT (var 1)))) zero *
    eqb (rem (modSub (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (sndT (var 1)))) zero

def shiftedCount (P c a b : PTm n) : PTm n :=
  ap2 (sumF shiftedBoth) P (pairT (pairT P c) (pairT a b))

ipra_subst shiftedCount

theorem shiftedBoth_at (P c a b u : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftedBoth u (pairT (pairT P c) (pairT a b)) ≐
      eqb (rem u a) zero * eqb (rem (modSub P c u) b) zero := by
  ipra_eval [shiftedBoth, subst_modSub]

theorem dvd_modSub_zero_iff {P b y : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (ey : Γ ⊢[PRAAx] P ≐ b * y) (u : PTm n) :
    Γ ⊢[PRAAx] eqb (rem (modSub P zero u) b) zero ≐ eqb (rem u b) zero := by
  have hb := pos_of_eq_mul hp (ey.eqTrans (mul_comm _ _))
  have hsum : Γ ⊢[PRAAx] rem (u + modSub P zero u) b ≐ zero :=
    (Division.rem_rem_of_mul hb hp ey).eqSymm.eqTrans
      ((congrAp2 remF (rem_add_modSub hp zero u) (.eqRefl b)).eqTrans
        ((congrAp2 remF (Division.div_mod_of_lt hp (Order.zero_lt_of_eq_succ hp)).andE₂ (.eqRefl b)).eqTrans
          (Division.div_mod_of_lt hb (Order.zero_lt_of_eq_succ hb)).andE₂))
  refine GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
  · have hm : ((rem (modSub P zero u) b ≐ zero) :: Γ) ⊢[PRAAx] dvd b (modSub P zero u) := Prf.hyp0
    exact dvd_sub' hb.wk hsum.wk hm
  · have hu : ((rem u b ≐ zero) :: Γ) ⊢[PRAAx] dvd b u := Prf.hyp0
    exact dvd_sub' hb.wk (dvd_congr (add_comm u (modSub P zero u)) hsum.wk) hu

theorem dvd_modSub_of_dvd_shift {P b y d w : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (ey : Γ ⊢[PRAAx] P ≐ b * y)
    (hd : Γ ⊢[PRAAx] rem d b ≐ zero) :
    Γ ⊢[PRAAx] eqb (rem (modSub P d w) b) zero ≐ eqb (rem w b) zero := by
  have hb := pos_of_eq_mul hp (ey.eqTrans (mul_comm _ _))
  have hrem : Γ ⊢[PRAAx] rem (modSub P d w) b ≐ rem (modSub P zero w) b := by
    refine (Division.rem_rem_of_mul hb hp ey).eqTrans
      (Prf.eqTrans ?_ (Division.rem_rem_of_mul hb hp ey).eqSymm)
    exact rem_add_congr hb
      (hd.eqTrans (Division.div_mod_of_lt hb (Order.zero_lt_of_eq_succ hb)).andE₂.eqSymm)
      (.eqRefl _)
  exact (Common.congrEqb hrem (.eqRefl zero)).eqTrans (dvd_modSub_zero_iff hp ey w)

private theorem shifted_count_of_sol {P c a b x y t : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a * x) (ey : Γ ⊢[PRAAx] P ≐ b * y)
    (hsol : Γ ⊢[PRAAx] rem (a * t) b ≐ rem c b) :
    Γ ⊢[PRAAx] shiftedCount P c a b ≐ count P a b := by
  let u₀ := rem (a * t) P
  have ha := pos_of_eq_mul hp (ex.eqTrans (mul_comm _ _))
  have hb := pos_of_eq_mul hp (ey.eqTrans (mul_comm _ _))
  have hu₀_a : Γ ⊢[PRAAx] rem u₀ a ≐ zero :=
    (Division.rem_rem_of_mul ha hp ex).eqTrans
      ((congrAp2 remF (add_zero (a * t)).eqSymm (.eqRefl a)).eqTrans
        ((rem_add_mul ha t zero).eqTrans
          (Division.div_mod_of_lt ha (Order.zero_lt_of_eq_succ ha)).andE₂))
  have hu₀_b : Γ ⊢[PRAAx] rem (modSub P c u₀) b ≐ zero := by
    have hsum : Γ ⊢[PRAAx] rem (u₀ + modSub P c u₀) b ≐ rem c b :=
      (Division.rem_rem_of_mul hb hp ey).eqSymm.eqTrans
        ((congrAp2 remF (rem_add_modSub hp c u₀) (.eqRefl b)).eqTrans
          (Division.rem_rem_of_mul hb hp ey))
    have hu₀_rem : Γ ⊢[PRAAx] rem (u₀ + zero) b ≐ rem c b :=
      (congrAp2 remF (add_zero u₀) (.eqRefl b)).eqTrans
        ((Division.rem_rem_of_mul hb hp ey).eqTrans hsol)
    exact (rem_cancel_left hb (hsum.eqTrans hu₀_rem.eqSymm)).eqTrans
      (Division.div_mod_of_lt hb (Order.zero_lt_of_eq_succ hb)).andE₂
  let p := pairT (pairT P c) (pairT a b)
  refine (sum_rotate shiftedBoth hp u₀ p).eqSymm.eqTrans ?_
  unfold count
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hw] with [hp, ha, ex, ey, hu₀_a, hu₀_b] using [p, u₀, rem, subst_ap2, subst_modSub]
  have eq_rot : ∀ a : PTm (n + 1), ∀ b : PTm (n + 1),
      inst2 (Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] shiftedBoth) a b =
        inst2 shiftedBoth (rem (fstT b + a) (fstT (sndT b))) (sndT (sndT b)) := by
    intro a b
    simp only [inst2, Syn.subst_subst]
    congr 1; funext j; fin_cases j <;> simp
  rw [eq_rot]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let w : PTm (n + 1) := var 0
  let u₀s := rem (S a * S t) (S P)
  let ps := pairT (pairT (S P) (S c)) (pairT (S a) (S b))
  have left_eq :=
    (Division.rem_rem_of_mul ha hp ex).eqTrans
      ((rem_add_congr ha
        (hu₀_a.eqTrans (Division.div_mod_of_lt ha (Order.zero_lt_of_eq_succ ha)).andE₂.eqSymm)
        (.eqRefl _)).eqTrans
        (congrAp2 remF (zero_add w) (.eqRefl _)))
  have right_eq :=
    (Common.congrEqb (congrAp2 remF (modSub_rotate hp (S c) u₀s w) (.eqRefl _)) (.eqRefl zero)).eqTrans
      (dvd_modSub_of_dvd_shift hp ey hu₀_b)
  refine ((congrInst2 shiftedBoth
      (congrAp2 remF
        (congrAdd (fst_pair u₀s (pairT (S P) ps)) (.eqRefl w))
        ((congrFst (snd_pair u₀s (pairT (S P) ps))).eqTrans (fst_pair (S P) ps)))
      ((congrSnd (snd_pair u₀s (pairT (S P) ps))).eqTrans (snd_pair (S P) ps))).eqTrans
      (shiftedBoth_at (S P) (S c) (S a) (S b) (rem (u₀s + w) (S P)))).eqTrans ?_
  exact (congrMul (Common.congrEqb left_eq (.eqRefl zero)) right_eq).eqTrans
      (both_at w (S a) (S b)).eqSymm

private theorem shifted_count_of_ndvd {P c a b x y : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a * x) (ey : Γ ⊢[PRAAx] P ≐ b * y)
    (hnd : Γ ⊢[PRAAx] neg (rem c (gcd a b) ≐ zero)) :
    Γ ⊢[PRAAx] shiftedCount P c a b ≐ zero := by
  have ha := pos_of_eq_mul hp (ex.eqTrans (mul_comm _ _))
  have hb := pos_of_eq_mul hp (ey.eqTrans (mul_comm _ _))
  have hg := gcd_pos (B := b) ha
  have gparts := gcd_dvd_at hg
  have gd1 := gparts.andE₁
  have gd2 := gparts.andE₂
  have egP : Γ ⊢[PRAAx] P ≐ gcd a b * (quo a (gcd a b) * x) :=
    ex.eqTrans ((congrMul (eq_of_dvd' hg gd1) (.eqRefl x)).eqTrans (mul_assoc _ _ _))
  refine Prf.eqTrans ?_ (sum_zeroB (Γ := Γ) P zero)
  unfold shiftedCount
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] with [hp, ha, hb, hg, gd1, gd2, egP, hnd] using [rem, quo, dvd, subst_ap2, subst_gcd]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let u : PTm (n + 1) := var 0
  have z_inst : inst2 (zero : PTm 2) u zero = zero := by simp [inst2]
  rw [z_inst]
  refine (shiftedBoth_at (S P) (S c) (S a) (S b) u).eqTrans ?_
  ipra_cases (eq_or_ne (rem u (S a)) zero) as [hua, hnua] with [hp, ha, hb, hg, gd1, gd2, egP, hnd]
  · ipra_cases (eq_or_ne (rem (modSub (S P) (S c) u) (S b)) zero) as [hub, hnub]
      with [hp, ha, hb, hg, gd1, gd2, egP, hnd, hua]
    · have du := dvd_trans' hg ha gd1 hua
      have dm_sub := dvd_trans' hg hb gd2 hub
      have dsum := dvd_add' hg du dm_sub
      have dc :=
        (Division.rem_rem_of_mul hg hp egP).eqSymm.eqTrans
          ((congrAp2 remF (rem_add_modSub hp (S c) u).eqSymm (.eqRefl _)).eqTrans
            ((Division.rem_rem_of_mul hg hp egP).eqTrans dsum))
      exact .botE _ (hnd.impE dc)
    · exact mul_eq_zero_of_right (eqb_of_ne hnub)
  · exact mul_eq_zero_of_left (eqb_of_ne hnua)

theorem shifted_count_eq {P c a b x y : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a * x) (ey : Γ ⊢[PRAAx] P ≐ b * y) :
    Γ ⊢[PRAAx] shiftedCount P c a b ≐ count P a b * eqb (rem c (gcd a b)) zero := by
  have ha := pos_of_eq_mul hp (ex.eqTrans (mul_comm _ _))
  have hb := pos_of_eq_mul hp (ey.eqTrans (mul_comm _ _))
  refine .orE (eq_or_ne (rem c (gcd a b)) zero) ?_ ?_
  · let Δ := (rem c (gcd a b) ≐ zero) :: Γ
    have hc : Δ ⊢[PRAAx] dvd (gcd a b) c := Prf.hyp0
    have rhs1 : Δ ⊢[PRAAx] count P a b ≐ count P a b * eqb (rem c (gcd a b)) zero :=
      ((congrMul (.eqRefl _) (eqb_of_eq hc)).eqTrans (Common.mul_one_right _)).eqSymm
    refine .orE (congruence_solvable ha.wk hb.wk hc) ?_ ?_
    · exact (shifted_count_of_sol hp.wk.wk ex.wk.wk ey.wk.wk Prf.hyp0).eqTrans rhs1.wk
    · exact (shifted_count_of_sol hp.wk.wk ex.wk.wk ey.wk.wk Prf.hyp0).eqTrans rhs1.wk
  · exact (shifted_count_of_ndvd hp.wk ex.wk ey.wk Prf.hyp0).eqTrans
      (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0)).eqSymm

theorem shifted_duality {P c a b x y : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a * x) (ey : Γ ⊢[PRAAx] P ≐ b * y) :
    Γ ⊢[PRAAx] x * y * shiftedCount P c x y ≐ P * amount (gcd x y) c := by
  have ea := ex.eqTrans (mul_comm _ _)
  have eb := ey.eqTrans (mul_comm _ _)
  have h1 := shifted_count_eq (c := c) hp ea eb
  have h2 := duality hp ex ey
  have h3 := count_eq hp ex ey
  unfold amount
  ipra_lc 𝔞 x * 𝔞 y * natEq h1 + 𝔞 (eqb (rem c (gcd x y)) zero) * natEq h2 +
    𝔞 P * 𝔞 (eqb (rem c (gcd x y)) zero) * natEq h3

#print axioms subst_modSub
#print axioms rem_cancel_left
#print axioms rem_idem
#print axioms modSub_lt
#print axioms rem_add_modSub
#print axioms modSub_mod_left
#print axioms modSub_mod_right
#print axioms modSub_rotate
#print axioms modSub_add_cancel
#print axioms sum_rotate
#print axioms subst_shiftedCount
#print axioms shiftedBoth_at
#print axioms dvd_modSub_zero_iff
#print axioms dvd_modSub_of_dvd_shift
#print axioms shifted_count_eq
#print axioms shifted_duality

end LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
