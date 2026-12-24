import IPRADerivations.DiophantineNumberTheory.PrimePowerProximity
import IPRADerivations.AnalyticNumberTheory.Zeta.DilationAveragedPrimeConverse
import IPRADerivations.Analysis.Optimization.RationalArgmin
import IPRADerivations.Foundations.FiniteAvoidance
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Probability.Variance

/-!
# Gaussian Score-Cluster, Annulus-Free Schedule, and Signed Spectral Prime-Band Excess Converse

General embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` imports) of
the finite Gaussian rate-cluster, monotone annulus-pigeonhole schedule, and explicit-formula
prime-band excess converse (cf. `pra/Derivations/RH-PRIME-BANDS.md` and the Dec 11, 2026 ERH
preprint §§3.2–3.5):

1. **Section 1 — General Annulus-Free Schedule Selection**:
   - `hit`, `step`, `rises`, `split`, `increasing`, `outside`, `clear`, `choose`, `choice`,
     `choose_zero`, `chosen_zero_at`, `choice_zero`:
     for any `N + 1` nonnegative gap terms `inst2 d i x` containing a zero-gap winner
     `inst2 d p x ≐ zero` (`p ≤ N`) and any nondecreasing schedule `inst2 R j y`, bounded
     search extracts `j < succ N` such that no gap lies in the open-closed window `[τ_j, τ_{j+1})`.

2. **Section 2 — Gaussian Rate Score, Peak Argmin, Center Completion-of-the-Square, & Far/Near Split**:
   - `score`, `leads`, `peak`, `peak_le`, `peak_leads`.
   - `loss`, `loss_zero`, `loss_identity`, `loss_square`, `loss_position`.
   - `near_real`, `heightCost`, `near_height`, `closePair`, `near_pair`.
   - `nearPeak`, `rateSide`, `rateGap`, `peak_center`, `peak_gap`, `loss_gap`.
   - `phaseSide`, `phaseClose`, `near_phase`, `cluster`, `cluster_at`, `cluster_split`.
   - `peakScale`, `windowExceeds`, `peak_excess`, `quadratic_cutoff`, `quadratic_excess`.

3. **Section 3 — Quantitative Cluster `η/2` Real-Part Floor & Guaranteed High-Ordinate Phase Window**:
   - `clusterPrecision`, `phaseDriftThreshold`, `close_pair_l1`, `lipschitz_eighth`,
     `phase_drift_eighth`, `cluster_real_part_floor`.
   - `high_ordinate_phase_window_exists`: when `y / D > 1/16` and `32 Pπ ≤ L Qπ`,
     `1 ≤ PrimePowerProximity.phaseIntervalCount D y Pπ Qπ L`.

4. **Section 4 — Signed Spectral Cluster-vs-Far/Tail Lower Bound & Unramified Prime-Excess Witness**:
   - `cluster_spectral_sum_lower` and `cluster_spectral_nonempty_lower`.
   - `explicit_formula_unramified_prime_lower` (combining with
     `DilationAveragedPrimeConverse.prime_power_completion_lower_transfer`).
   - `gaussian_cluster_prime_excess_witness` (extracting an active dilation `u_⋆ < U` with
     `1 ≤ η(u_⋆)` and `B_target ≤ S_unram(u_⋆)` via
     `DilationAveragedPrimeConverse.dilation_avg_lower_witness`).
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GaussianClusterPrimeExcess

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open LeanProofs.IPRA.Foundations.FiniteAvoidance
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (left rationalLE rationalLE_congr value selected selected_minimal selected_spec
  subst_selected)
open LeanProofs.IPRA.DiophantineNumberTheory.PrimePowerProximity
  (intervalEtaDen phaseIntervalCount phase_window_count_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.DilationAveragedPrimeConverse
  (mulBody inst2_mulBody lowerWitnessTest dilation_avg_lower_witness
   prime_power_completion_lower_transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_shift' {k m : ℕ} (σ : Fin k → PTm m) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  simp only [Syn.shift, Syn.subst_subst]; congr 1

/-! ## Section 1: General Annulus-Free Schedule Selection -/

/-- Threshold indicator `[A ≤ a]`. -/
def hit (A a : PTm n) : PTm n := eqb (monus A a) zero

/-- First-crossing indicator `hit A b ∸ hit A a`. -/
def step (A a b : PTm n) : PTm n := monus (hit A b) (hit A a)

ipra_subst hit
ipra_subst step [subst_hit]

theorem hit_on {A a : PTm n} (h : Γ ⊢[PRAAx] le A a) : Γ ⊢[PRAAx] hit A a ≐ one :=
  eqb_of_eq h

theorem hit_off {A a : PTm n} (h : Γ ⊢[PRAAx] lt a A) : Γ ⊢[PRAAx] hit A a ≐ zero :=
  eqb_of_ne (.impI (not_succ_le_self a _ (le_trans h.wk Prf.hyp0)))

theorem hit_bit (A a : PTm n) : Γ ⊢[PRAAx] (hit A a ≐ zero) ⋎ (hit A a ≐ one) := by
  ipra_rcases lt_or_le a A as h | h
  · exact .orI₁ (hit_off h)
  · exact .orI₂ (hit_on h)

/-- Each gap enters the upper set at most once along a nondecreasing sequence. -/
theorem rises (A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] hit A a + sg (step A a b) ≐ hit A b := by
  unfold step
  ipra_rcases lt_or_le a A as w | w with [h]
  · ipra_rw [hit_off w, monus_zero, zero_add]
    ipra_rcases hit_bit A b as u | u
    · ipra_rw [u, sg_zero]
    · ipra_rw [u, sg_succ]
  · ipra_rw [hit_on w, hit_on (le_trans w h), monus_self, sg_zero, add_zero]

/-- If no transition occurs between `a` and `b`, either `A ≤ a` or `b < A`. -/
theorem split {A a b : PTm n} (h : Γ ⊢[PRAAx] step A a b ≐ zero) :
    Γ ⊢[PRAAx] le A a ⋎ lt b A := by
  unfold step at h
  ipra_rcases lt_or_le a A as u | u with [h]
  · ipra_rcases lt_or_le b A as v | v with [h, u]
    · exact .orI₂ v
    · ipra_rw [hit_off u, hit_on v, monus_zero] at h
      exact .botE _ (succ_ne_zero' _ h)
  · exact .orI₁ u

section Annulus

variable (d R : PTm 2)

/-- Packed threshold and parameter pair `(A, (x, y))`. -/
def annulusData (A x y : PTm n) : PTm n := pairT A (pairT x y)

/-- Scaled gap `d_i(x) · R_j(y)^2`. -/
def annulusAmount (i j x y : PTm n) : PTm n := inst2 d i x * inst2 R j y * inst2 R j y

/-- Monotonicity predicate `R_0(y) ≤ R_1(y) ≤ ... ≤ R_T(y)`. -/
def increasing (T y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶ le (inst2 R (var 0) (Syn.shift y))
    (inst2 R (succ (var 0)) (Syn.shift y)))

ipra_subst annulusData
ipra_subst annulusAmount
ipra_subst increasing [subst_up_shift', Syn.up]

/-- Avoidance test: step `j` crosses threshold `A` for entry `i`. -/
def annulusBad : PTm 3 :=
  let A := fstT (var 2)
  let x := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  step A (annulusAmount d R (var 1) (var 0) x y) (annulusAmount d R (var 1) (succ (var 0)) x y)

theorem annulusBad_at (i j A x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (annulusBad d R) j i (annulusData A x y) ≐
      step A (annulusAmount d R i j x y) (annulusAmount d R i (succ j) x y) := by
  unfold annulusData
  ipra_eval [annulusBad, subst_annulusAmount, subst_step]

theorem annulusCol_at (i j A x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (aB (annulusBad d R))) j (pairT i (annulusData A x y)) ≐
      sg (step A (annulusAmount d R i j x y) (annulusAmount d R i (succ j) x y)) := by
  rw [inst2_colB, inst3_aB]
  ipra_rw [fst_pair, snd_pair, annulusBad_at d R]

theorem annulusMonotone (i j x y : PTm n)
    (h : Γ ⊢[PRAAx] le (inst2 R j y) (inst2 R (succ j) y)) :
    Γ ⊢[PRAAx] le (annulusAmount d R i j x y) (annulusAmount d R i (succ j) x y) :=
  Common.mul_le_mul (mul_le_mul_left _ h) h

theorem annulusTelescope (i T A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R T y) :
    Γ ⊢[PRAAx] le (colCount (annulusBad d R) T i (annulusData A x y))
      (hit A (annulusAmount d R i T x y)) := by
  unfold colCount
  ipra_induct_upto T (le_QF _ _) using [subst_annulusData, subst_hit, subst_annulusAmount]
  · exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih, hj] using [subst_annulusData, subst_hit, subst_annulusAmount]
    have r := rises (Syn.shift A)
      (annulusMonotone d R (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift y)
        (h.allOpen.wk2.impE hj))
    exact le_congr ((sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) (annulusCol_at d R _ _ _ _ _))).eqSymm
      r (add_le_add_right _ ih)

theorem annulusOnce (i T A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R T y) :
    Γ ⊢[PRAAx] le (colCount (annulusBad d R) T i (annulusData A x y)) one := by
  refine le_trans (annulusTelescope d R i T A x y h) ?_
  ipra_rcases hit_bit A (annulusAmount d R i T x y) as z | z
  · exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr z.eqSymm (.eqRefl _) (le_refl _)

/-- First annulus index avoiding all `N` gap constraints. -/
def choose (N A x y : PTm n) : PTm n := good (annulusBad d R) (succ N) N (annulusData A x y)

/-- Gap `u` avoids the annulus `[v, w)` at threshold `A`: `A ≤ u v^2` or `u w^2 < A`. -/
def outside (u A v w : PTm n) : Fm PTm n := le A (u * v * v) ⋎ lt (u * w * w) A

/-- All gaps `i < N` avoid annulus step `j`. -/
def clear (N j A x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ outside (inst2 d (var 0) (Syn.shift x)) (Syn.shift A)
    (inst2 R (Syn.shift j) (Syn.shift y)) (inst2 R (succ (Syn.shift j)) (Syn.shift y)))

ipra_subst choose [good, LeanProofs.IPRA.Foundations.BoundedReflection.wit, subst_annulusData]
ipra_subst outside
ipra_subst clear [subst_up_shift', Syn.up, subst_outside]

theorem detect (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.BoundedReflection.exB (gB (annulusBad d R))
      (succ N) (pairT N (annulusData A x y)) ≐ one := by
  refine exists_good (annulusBad d R) (L := one) ?_
    (lt_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (le_refl _))
  ipra_enter [hi] with [h] using [subst_increasing, subst_annulusData]
  exact annulusOnce d R _ _ _ _ _ h

theorem choice (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y) :
    let j := choose d R N A x y
    Γ ⊢[PRAAx] lt j (succ N) ⋏ clear d R N j A x y := by
  intro j
  have e := detect d R N A x y h
  refine .andI (good_lt _ e) ?_
  unfold j
  ipra_enter [hi] with [h] using [subst_increasing, subst_outside, subst_choose]
  have u := detect d R _ (Syn.shift A) (Syn.shift x) _ h
  exact split ((annulusBad_at d R _ _ _ _ _).eqSymm.eqTrans (good_at _ u hi))

def packed (N p x : PTm n) : PTm n := pairT N (pairT p x)

def reduced : PTm 2 :=
  let p := fstT (sndT (var 1))
  inst2 d (sel (eqb (var 0) p) (fstT (var 1)) (var 0)) (sndT (sndT (var 1)))

/-- Annulus choice over `N + 1` entries containing a zero-gap winner `p ≤ N`. -/
def choose_zero (N p A x y : PTm n) : PTm n :=
  choose (reduced d) R N A (packed N p x) y

ipra_subst packed
ipra_subst choose_zero [subst_choose, subst_packed]

theorem reduced_at (i N p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (reduced d) i (packed N p x) ≐ inst2 d (sel (eqb i p) N i) x := by
  unfold packed
  ipra_eval [reduced, sel]
  change Γ ⊢[PRAAx] inst2 d (sel (eqb i (fstT (sndT (pairT N (pairT p x)))))
      (fstT (pairT N (pairT p x))) i) (sndT (sndT (pairT N (pairT p x)))) ≐ _
  ipra_rw [snd_pair, fst_pair, snd_pair, fst_pair] using [sel]

theorem chosen_at {i : PTm n} (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let j := choose d R N A x y
    Γ ⊢[PRAAx] outside (inst2 d i x) A (inst2 R j y) (inst2 R (succ j) y) :=
  split ((annulusBad_at d R i _ _ _ _).eqSymm.eqTrans (good_at _ (detect d R N A x y h) hi))

theorem zero_outside (A v w : PTm n) : Γ ⊢[PRAAx] outside zero A v w := by
  unfold outside
  ipra_rw [zero_mul, zero_mul, zero_mul, zero_mul]
  ipra_rcases lt_or_le zero A as z | z
  · exact .orI₂ z
  · exact .orI₁ z

theorem chosen_zero_at {i : PTm n} (N p A x y : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hp : Γ ⊢[PRAAx] le p N) (z : Γ ⊢[PRAAx] inst2 d p x ≐ zero)
    (hi : Γ ⊢[PRAAx] le i N) :
    let j := choose_zero d R N p A x y
    Γ ⊢[PRAAx] outside (inst2 d i x) A (inst2 R j y) (inst2 R (succ j) y) := by
  dsimp only [choose_zero]
  ipra_rcases eq_or_ne i p as e | e with [hp, z, h, hi]
  · ipra_rw [e, z] using [subst_outside]
    exact zero_outside _ _ _
  ipra_rcases lt_or_eq_of_le hi as w | w with [hp, h, e]
  · have r := chosen_at (reduced d) R N A (packed N p x) y h w
    ipra_rw [reduced_at d, sel_zero (eqb_of_ne e)] at r using [subst_outside]
    exact r
  ipra_rcases lt_or_eq_of_le hp as u | u with [h, e, w]
  · have r := chosen_at (reduced d) R N A (packed N p x) y h u
    ipra_rw [reduced_at d, sel_one (eqb_of_eq (.eqRefl p))] at r using [subst_outside]
    ipra_rw [w] using [subst_outside]
    exact r
  · exact .botE _ (e.impE (w.eqTrans u.eqSymm))

/-- **General Annulus-Free Schedule Witness**: for any `N + 1` nonnegative gap terms containing a
zero-gap entry `p ≤ N` and any nondecreasing schedule `R_0 ≤ ... ≤ R_{N+1}`, `choose_zero`
returns `j < N + 1` such that every gap `i ≤ N` avoids `[R_j, R_{j+1})`. -/
theorem choice_zero (N p A x y : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hp : Γ ⊢[PRAAx] le p N) (z : Γ ⊢[PRAAx] inst2 d p x ≐ zero) :
    let j := choose_zero d R N p A x y
    Γ ⊢[PRAAx] lt j (succ N) ⋏ clear d R (succ N) j A x y := by
  intro j
  refine .andI (choice (reduced d) R N A (packed N p x) y h).andE₁ ?_
  unfold j
  ipra_enter [hi] with [h, hp, z] using [subst_increasing, subst_outside, subst_choose_zero]
  exact chosen_zero_at d R _ _ _ _ _ h hp z (Common.le_of_lt_succ hi)

end Annulus

/-! ## Section 2: Gaussian Rate Score, Peak Argmin, Center Completion-of-the-Square, & Cluster Split -/

/-- Cleared Gaussian score `2 C D x + (D - x)^2 + v^2`. -/
def score (C D x v : PTm n) : PTm n := two * C * D * x + ad D x * ad D x + v * v

/-- `(x, y)` leads `(u, v)` in the Gaussian score plus quadratic abscissa bonus. -/
def leads (C D x y u v : PTm n) : Fm PTm n :=
  le (score C D u y + u * u) (score C D x v + x * x)

ipra_subst score [ad]

/-- Negated score encoded for `RationalArgmin.selected`. -/
def negativeScore (C D x y : PTm n) : PTm n :=
  pairT (pairT (y * y) (score C D x zero + x * x)) zero

ipra_subst negativeScore

def peakBody (X Y : PTm 2) : PTm 2 :=
  let z := var 1
  negativeScore (fstT z) (fstT (sndT z))
    (inst2 X (var 0) (sndT (sndT z))) (inst2 Y (var 0) (sndT (sndT z)))

/-- Selected peak index `a ≤ k` maximizing `score C D x_i y_i + x_i^2`. -/
def peak (X Y : PTm 2) (C D k p : PTm n) : PTm n :=
  selected (PTm.toPR (peakBody X Y)) k (pairT C (pairT D p))

ipra_subst peak [subst_selected]

theorem peak_le (X Y : PTm 2) (C D k p : PTm n) :
    Γ ⊢[PRAAx] le (peak X Y C D k p) k := selected_spec _ _ _

private theorem peak_at (X Y : PTm 2) (C D i p : PTm n) :
    Γ ⊢[PRAAx] value (PTm.toPR (peakBody X Y)) i (pairT C (pairT D p)) ≐
      negativeScore C D (inst2 X i p) (inst2 Y i p) := by
  refine (toPR_eq (Γ := Γ) (peakBody X Y) ![i, pairT C (pairT D p)]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 (peakBody X Y) i (pairT C (pairT D p)) ≐ _
  ipra_eval [peakBody]
  have e := (snd_pair (Γ := Γ) C (pairT D p)).sndE
  change Γ ⊢[PRAAx] negativeScore C D (inst2 X i _) (inst2 Y i _) ≐ _
  ipra_rw [e] using [subst_negativeScore]

private theorem read_score (C D x y u v : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (negativeScore C D x y) (negativeScore C D u v)) :
    Γ ⊢[PRAAx] leads C D x y u v := by
  unfold rationalLE left numeratorOf denominatorOf negativeScore at h
  dsimp only at h
  repeat ipra_rw [fst_pair] at h
  repeat ipra_rw [snd_pair] at h
  unfold leads score
  unfold score at h
  ipra_le sl h

theorem peak_leads (X Y : PTm 2) (C D k p i : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    let j := peak X Y C D k p
    Γ ⊢[PRAAx] leads C D (inst2 X j p) (inst2 Y j p) (inst2 X i p) (inst2 Y i p) := by
  intro j
  exact read_score _ _ _ _ _ _ (rationalLE_congr (peak_at X Y C D j p) (peak_at X Y C D i p)
    (selected_minimal _ k i _ hi))

/-- Cleared center loss `2 C D^2 (f_⋆(w_0) - f_i(w_0))`. -/
def loss (C D x y u v : PTm n) : PTm n :=
  monus (score C D x v + two * x * x) (score C D u y + two * x * u)

ipra_subst loss [subst_score]

theorem loss_zero (C D x y : PTm n) : Γ ⊢[PRAAx] loss C D x y x y ≐ zero := monus_self _

theorem loss_identity (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    Γ ⊢[PRAAx] score C D x v + two * x * x ≐ score C D u y + two * x * u + loss C D x y u v := by
  apply eq_add_of_le
  ipra_cases (le_total u x) as [a, b] with [h]
  · ipra_le sl h + sl a * sl a
  · ipra_le sl h + sl b * sl b

/-- Completed square bound `(x - u)^2 ≤ loss C D x y u v`. -/
theorem loss_square (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    Γ ⊢[PRAAx] le (x * x + u * u) (two * x * u + loss C D x y u v) := by
  have t := le_congr (.eqRefl _) (loss_identity C D x y u v h) (le_refl _)
  ipra_le sl t + sl h

/-- Exact difference of squared ordinates in terms of center loss and abscissa difference. -/
theorem loss_position (C D x y u v : PTm n) (h : Γ ⊢[PRAAx] leads C D x y u v) :
    let A := two * C * D + num 3 * x + u
    Γ ⊢[PRAAx] A * x + two * D * u + v * v ≐ A * u + two * D * x + y * y + loss C D x y u v := by
  intro A
  have t := loss_identity C D x y u v h
  unfold score at t
  unfold A
  ipra_lc natEq t - natEq (ad_sq (Γ := Γ) D x) + natEq (ad_sq (Γ := Γ) D u)

private theorem root_diff (D a b : PTm n)
    (h : Γ ⊢[PRAAx] le (a * a + b * b) (two * a * b + D * D)) :
    Γ ⊢[PRAAx] le a (b + D) := by
  ipra_cases (lt_or_le (b + D) a) as [bad, ok] with [h]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl h + sl bad * (sl bad + 2 + 2 * 𝔞 D) + 2 * 𝔞 D
  · exact ok

/-- Small loss forces abscissa proximity `|x - u| ≤ D / R`. -/
theorem near_real (C D R x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v * R * R) (D * D)) :
    Γ ⊢[PRAAx] le (R * x) (R * u + D) ⋏ le (R * u) (R * x + D) := by
  have t := loss_square C D x y u v h
  refine .andI ?_ ?_
  · apply root_diff
    ipra_le 𝔞 R * 𝔞 R * sl t + sl small
  · apply root_diff
    ipra_le 𝔞 R * 𝔞 R * sl t + sl small

def heightCost (C : PTm n) : PTm n := two * C + num 11

/-- Small loss bounds squared ordinate difference uniformly down to height `0`. -/
theorem near_height (C D R x y u v : PTm n)
    (hr : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] le x (two * D)) (hu : Γ ⊢[PRAAx] le u (two * D))
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v * R * R) (D * D)) :
    let E := heightCost C * D * D
    Γ ⊢[PRAAx] le (R * y * y) (R * v * v + E) ⋏ le (R * v * v) (R * y * y + E) := by
  intro E
  ipra_rcases (near_real C D R x y u v h small) as ⟨a, b⟩
  have e := loss_position C D x y u v h
  have t := le_congr (.eqRefl _) e (le_refl _)
  have s := le_congr (.eqRefl _) e.eqSymm (le_refl _)
  unfold E heightCost
  refine .andI ?_ ?_
  · ipra_le 𝔞 R * sl s + (2 * 𝔞 C * 𝔞 D + 3 * 𝔞 x + 𝔞 u) * sl a + 2 * 𝔞 D * sl b +
      𝔞 D * (3 * sl hx + sl hu + 𝔞 D) + 𝔞 R * 𝔞 (loss C D x y u v)
  · ipra_le 𝔞 R * sl t + (2 * 𝔞 C * 𝔞 D + 3 * 𝔞 x + 𝔞 u) * sl b + 2 * 𝔞 D * sl a +
      𝔞 D * (3 * sl hx + sl hu) + sl small + 𝔞 (loss C D x y u v) * 𝔞 R * sl hr

def closePair (D m x y : PTm n) : Fm PTm n :=
  le (m * x) (m * y + D) ⋏ le (m * y) (m * x + D)

private theorem height_diff (D R E m y v : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (fit : Γ ⊢[PRAAx] le (E * m * m) R)
    (h : Γ ⊢[PRAAx] le (R * y * y) (R * v * v + E * D * D)) :
    Γ ⊢[PRAAx] le (m * y) (m * v + D) := by
  ipra_cases (le_total y v) as [a, b] with [h, hr, fit]
  · ipra_le 𝔞 m * sl a + 𝔞 D
  apply root_diff
  apply Common.mul_cancel_le hr
  ipra_le 𝔞 m * 𝔞 m * sl h + 𝔞 D * 𝔞 D * sl fit + 2 * 𝔞 m * 𝔞 m * 𝔞 R * 𝔞 v * sl b

private theorem narrow (D R m x u : PTm n)
    (hm : Γ ⊢[PRAAx] le m R) (h : Γ ⊢[PRAAx] le (R * x) (R * u + D)) :
    Γ ⊢[PRAAx] le (m * x) (m * u + D) := by
  ipra_cases (le_total x u) as [a, b] with [hm, h]
  · ipra_le 𝔞 m * sl a + 𝔞 D
  · ipra_le sl h + sl hm * sl b

/-- Small loss at scale `R ≥ (2 C + 11) m^2` gives `1/m` proximity in both coordinates. -/
theorem near_pair (C D R m x y u v : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (fit : Γ ⊢[PRAAx] le (heightCost C * m * m) R)
    (hx : Γ ⊢[PRAAx] le x (two * D)) (hu : Γ ⊢[PRAAx] le u (two * D))
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (small : Γ ⊢[PRAAx] le (loss C D x y u v * R * R) (D * D)) :
    Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v := by
  have e : Γ ⊢[PRAAx] le m R := by
    unfold heightCost at fit
    ipra_le sl fit + (2 * 𝔞 C + 10) * 𝔞 m * 𝔞 m + 𝔞 m * sl hm
  have hr := le_trans hm e
  ipra_rcases (near_real C D R x y u v h small) as ⟨a, b⟩
  ipra_rcases (near_height C D R x y u v hr hx hu h small) as ⟨c, d⟩
  exact .andI (.andI (narrow _ _ _ _ _ e a) (narrow _ _ _ _ _ e b))
    (.andI (height_diff _ _ _ _ _ _ hr fit c) (height_diff _ _ _ _ _ _ hr fit d))

/-- Peak window condition `|W/V - (1 + x/(C D))| ≤ 1/(4 C R)`. -/
def nearPeak (C D R V W x : PTm n) : Fm PTm n :=
  let a := num 4 * R * C * D * W
  let b := num 4 * R * (C * D + x) * V
  le b (a + D * V) ⋏ le a (b + D * V)

def rateSide (C D V W x v : PTm n) : PTm n :=
  two * C * D * W * x + V * (ad D x * ad D x + v * v)

/-- Far-competitor rate gap `f_⋆(w) - f_i(w) ≥ 1/(4 C R^2)` (cleared). -/
def rateGap (C D R V W x y u v : PTm n) : Fm PTm n :=
  le (two * R * R * rateSide C D V W u y + D * D * V)
    (two * R * R * rateSide C D V W x v)

theorem peak_center (C D R x : PTm n) :
    Γ ⊢[PRAAx] nearPeak C D R (C * D) (C * D + x) x := by
  unfold nearPeak
  exact .andI (by ipra_le!) (by ipra_le!)

theorem peak_gap (C D R V W x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (near : Γ ⊢[PRAAx] nearPeak C D R V W x)
    (far : Γ ⊢[PRAAx] le (D + R * u) (R * x) ⋎ le (D + R * x) (R * u)) :
    Γ ⊢[PRAAx] rateGap C D R V W x y u v := by
  unfold leads score at h
  unfold nearPeak at near
  ipra_rcases near as ⟨lo, hi⟩
  unfold rateGap rateSide
  ipra_cases (le_total u x) as [a, b] with [h, lo, hi, far]
  · have e : le u x :: Γ ⊢[PRAAx] le (D + R * u) (R * x) := by
      ipra_cases far as [z, z'] with [a]
      · exact z
      · ipra_le sl z' + 2 * 𝔞 R * sl a
    ipra_le 2 * 𝔞 R * 𝔞 R * 𝔞 V * sl h + 𝔞 R * sl a * sl lo + 𝔞 V * (2 * 𝔞 R * sl a + 𝔞 D) * sl e
  · have e : le x u :: Γ ⊢[PRAAx] le (D + R * x) (R * u) := by
      ipra_cases far as [z, z'] with [b]
      · ipra_le sl z + 2 * 𝔞 R * sl b
      · exact z'
    ipra_le 2 * 𝔞 R * 𝔞 R * 𝔞 V * sl h + 𝔞 R * sl b * sl hi + 𝔞 V * (2 * 𝔞 R * sl b + 𝔞 D) * sl e

/-- Far-competitor rate-gap persistence across the entire peak window `|w - w_0| ≤ 1/(4 C R)`. -/
theorem loss_gap (C D R V W x y u v : PTm n)
    (h : Γ ⊢[PRAAx] leads C D x y u v)
    (near : Γ ⊢[PRAAx] nearPeak C D R V W x)
    (far : Γ ⊢[PRAAx] le (D * D) (loss C D x y u v * R * R)) :
    Γ ⊢[PRAAx] rateGap C D R V W x y u v := by
  have t := le_congr (.eqRefl _) (loss_identity C D x y u v h).eqSymm (le_refl _)
  unfold score at t
  unfold nearPeak at near
  ipra_rcases near as ⟨lo, hi⟩
  ipra_cases (lt_or_le (R * x) (D + R * u)) as [a, a'] with [lo, hi, far, h, t]
  · ipra_cases (lt_or_le (R * u) (D + R * x)) as [b, b'] with [lo, hi, far, h, t, a]
    · unfold rateGap rateSide
      ipra_cases (le_total u x) as [p, q] with [lo, hi, far, t, a, b]
      · ipra_le 2 * 𝔞 R * 𝔞 R * 𝔞 V * sl t + 𝔞 R * sl p * sl lo + 𝔞 V * (2 * sl far + 𝔞 D * (sl a + 1))
      · ipra_le 2 * 𝔞 R * 𝔞 R * 𝔞 V * sl t + 𝔞 R * sl q * sl hi + 𝔞 V * (2 * sl far + 𝔞 D * (sl b + 1))
    · exact peak_gap C D R V W x y u v h (.andI lo hi) (.orI₂ b')
  · exact peak_gap C D R V W x y u v h (.andI lo hi) (.orI₁ a')

/-- Cleared imaginary phase-slope term `y (C D W + V x) + v V D`. -/
def phaseSide (C D V W x y v : PTm n) : PTm n := y * (C * D * W + V * x) + v * V * D

/-- Cleared phase-slope proximity `|φ_i(w) - φ_⋆(w)| ≤ (2 C + H + 3)/(C m)`. -/
def phaseClose (C D H V W m x y u v : PTm n) : Fm PTm n :=
  let a := m * phaseSide C D V W x y v
  let b := m * phaseSide C D V W u v y
  let e := (two * C + H + num 3) * D * D * V
  le a (b + e) ⋏ le b (a + e)

theorem near_phase (C D H V W m x y u v : PTm n)
    (hw : Γ ⊢[PRAAx] le W (two * V))
    (hy : Γ ⊢[PRAAx] le y (H * D)) (hu : Γ ⊢[PRAAx] le u (two * D))
    (h : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v) :
    Γ ⊢[PRAAx] phaseClose C D H V W m x y u v := by
  unfold closePair at h
  ipra_rcases h as ⟨h₁, c, d⟩
  ipra_rcases h₁ as ⟨a, b⟩
  unfold phaseClose phaseSide
  refine .andI ?_ ?_
  · ipra_le 𝔞 y * 𝔞 V * sl a + (𝔞 C * 𝔞 D * 𝔞 W + 𝔞 V * 𝔞 u) * sl c + 𝔞 V * 𝔞 D * sl d +
      𝔞 D * 𝔞 V * (sl hy + sl hu) + 𝔞 C * 𝔞 D * 𝔞 D * sl hw
  · ipra_le 𝔞 y * 𝔞 V * sl b + (𝔞 C * 𝔞 D * 𝔞 W + 𝔞 V * 𝔞 u) * sl d + 𝔞 V * 𝔞 D * sl c +
      𝔞 D * 𝔞 V * (sl hy + sl hu) + 𝔞 C * 𝔞 D * 𝔞 D * sl hw

def lossBody (X Y : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let p := sndT (var 1)
  loss (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z))
    (inst2 X (var 0) p) (inst2 Y (var 0) p)

def lossData (C D x y p : PTm n) : PTm n := pairT (pairT (pairT C D) (pairT x y)) p
ipra_subst lossData

private theorem read_loss (X Y : PTm 2) (C D x y p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lossBody X Y) i (lossData C D x y p) ≐
      loss C D x y (inst2 X i p) (inst2 Y i p) := by
  ipra_eval [lossBody, lossData]
  change Γ ⊢[PRAAx] loss C D x y (inst2 X i _) (inst2 Y i _) ≐ _
  ipra_rw [snd_pair] using [subst_loss]

/-- Annulus-free radius-schedule index selected for the peak mode of `(X, Y)`. -/
def cluster (X Y R : PTm 2) (C D k p q : PTm n) : PTm n :=
  let a := peak X Y C D k p
  choose_zero (lossBody X Y) R k a (D * D)
    (lossData C D (inst2 X a p) (inst2 Y a p) p) q

ipra_subst cluster [subst_choose_zero, subst_lossData, subst_peak]

theorem cluster_at (X Y R : PTm 2) (C D k p q i : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ k) q) (hi : Γ ⊢[PRAAx] le i k) :
    let a := peak X Y C D k p
    let j := cluster X Y R C D k p q
    let z := loss C D (inst2 X a p) (inst2 Y a p) (inst2 X i p) (inst2 Y i p)
    Γ ⊢[PRAAx] lt j (succ k) ⋏ outside z (D * D) (inst2 R j q) (inst2 R (succ j) q) := by
  intro a j z
  let s := lossData C D (inst2 X a p) (inst2 Y a p) p
  have ha := peak_le (Γ := Γ) X Y C D k p
  have hz : Γ ⊢[PRAAx] inst2 (lossBody X Y) a s ≐ zero :=
    (read_loss X Y _ _ _ _ _ _).eqTrans (loss_zero _ _ _ _)
  refine .andI (choice_zero (lossBody X Y) R k a (D * D) s q h ha hz).andE₁ ?_
  have t := chosen_zero_at (lossBody X Y) R k a (D * D) s q h ha hz hi
  unfold s at t
  ipra_rw [read_loss] at t using [subst_outside, subst_choose_zero]
  exact t

/-- **Dichotomy at the Selected Cluster Step**: every mode `i ≤ k` either loses in Gaussian rate
throughout `nearPeak` or lies within `1/m` in both coordinates with controlled phase slope. -/
theorem cluster_split (X Y R : PTm 2) (C D H V W k p q i m : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ k) q)
    (hi : Γ ⊢[PRAAx] le i k) (hm : Γ ⊢[PRAAx] le one m)
    (hw : Γ ⊢[PRAAx] le W (two * V)) :
    let a := peak X Y C D k p
    let x := inst2 X a p
    let y := inst2 Y a p
    let u := inst2 X i p
    let v := inst2 Y i p
    let j := cluster X Y R C D k p q
    let r := inst2 R j q
    (Γ ⊢[PRAAx] le x (two * D)) → (Γ ⊢[PRAAx] le u (two * D)) →
    (Γ ⊢[PRAAx] le y (H * D)) →
    (Γ ⊢[PRAAx] nearPeak C D r V W x) →
    (Γ ⊢[PRAAx] le (heightCost C * m * m) (inst2 R (succ j) q)) →
    (Γ ⊢[PRAAx] rateGap C D r V W x y u v ⋎
      ((closePair D m x u ⋏ closePair D m y v) ⋏ phaseClose C D H V W m x y u v)) := by
  intro a x y u v j r hx hu hy near fit
  have lead := peak_leads X Y C D k p i hi
  have gap := (cluster_at X Y R C D k p q i h hi).andE₂
  unfold outside at gap
  ipra_cases gap as [far, small] with [hx, hu, hy, near, fit, lead, hm, hw]
  · exact .orI₁ (loss_gap _ _ _ _ _ _ _ _ _ lead near far)
  · have close := near_pair _ _ _ _ _ _ _ _ hm fit hx hu lead (le_of_lt small)
    exact .orI₂ (.andI close (near_phase _ _ _ _ _ _ _ _ _ _ hw hy hu close))

/-- Peak Gaussian inverse-variance scale `C = 1 + 1024 T + 32 T H^2`. -/
def peakScale (T H : PTm n) : PTm n := one + num 1024 * T + num 32 * T * H * H

/-- Cleared window rate threshold `(x/D - 1) W/V + P ((D - x)^2 - y^2)/(2 A D^2) > -1/2 + 8/(256 T)`. -/
def windowExceeds (A P V W T D x y : PTm n) : Fm PTm n :=
  lt (num 256 * T * (two * A * D * D * W + P * V * y * y) + num 8 * (two * A * D * D * V))
    (num 256 * T * (two * A * D * x * W + P * V * ad D x * ad D x) + num 128 * T * (two * A * D * D * V))

private theorem center_excess (C D T x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le one C)
    (scale : Γ ⊢[PRAAx] le (num 256 * T) C)
    (hx : Γ ⊢[PRAAx] le x (two * D)) (h : Γ ⊢[PRAAx] leads C D x y u v)
    (root : Γ ⊢[PRAAx] lt ((num 8 * T + one) * D) ((num 16 * T) * u))
    (hy : Γ ⊢[PRAAx] le (num 32 * T * v * v) (C * D * D)) :
    Γ ⊢[PRAAx] lt (num 256 * T * (two * C * D * D + y * y) + num 10 * (two * C * D * D))
      (num 256 * T * (two * C * D * x + ad D x * ad D x) + num 128 * T * (two * C * D * D)) := by
  unfold leads score at h
  ipra_le 256 * 𝔞 T * sl h + 32 * 𝔞 C * 𝔞 D * sl root + 8 * sl hy +
    256 * 𝔞 T * (𝔞 (ad D u) * 𝔞 (ad D u) + 𝔞 u * 𝔞 u + (2 * 𝔞 D + 𝔞 x) * sl hx) +
    4 * 𝔞 D * 𝔞 D * sl scale + 32 * (𝔞 C * sl hd + sl hc) + 31

private theorem peak_upper (T H D R V W x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] le x (two * D))
    (hw : Γ ⊢[PRAAx] nearPeak (peakScale T H) D R V W x) :
    Γ ⊢[PRAAx] le (num 256 * T * W) (num 256 * T * V + V) := by
  let C := peakScale T H
  have hc : Γ ⊢[PRAAx] le one C := by unfold C peakScale; ipra_le!
  have hh : Γ ⊢[PRAAx] le (num 1024 * T) C := by unfold C peakScale; ipra_le!
  have h := hw.andE₂
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul (num 4) R (by ipra_le!) hr) hc) hd)
  unfold C at hc hh ⊢
  ipra_le 256 * 𝔞 T * sl h + 1024 * 𝔞 T * 𝔞 R * 𝔞 V * sl hx +
    𝔞 D * 𝔞 V * (4 * 𝔞 R * sl hh + 𝔞 T * (2048 * sl hr + 1792))

private theorem peak_lower (T H D R V W x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hw : Γ ⊢[PRAAx] nearPeak (peakScale T H) D R V W x) :
    Γ ⊢[PRAAx] le (num 256 * T * V) (num 256 * T * W + V) := by
  let C := peakScale T H
  have hc : Γ ⊢[PRAAx] le one C := by unfold C peakScale; ipra_le!
  have hh : Γ ⊢[PRAAx] le (num 1024 * T) C := by unfold C peakScale; ipra_le!
  have h := hw.andE₁
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul (num 4) R (by ipra_le!) hr) hc) hd)
  unfold C at hh ⊢
  ipra_le 256 * 𝔞 T * sl h + 1024 * 𝔞 T * 𝔞 R * 𝔞 V * 𝔞 x +
    𝔞 D * 𝔞 V * (4 * 𝔞 R * sl hh + 𝔞 T * (4096 * sl hr + 3840))

/-- If the list contains a crossed entry `(u, v)` with `Re > 1/2 + 1/(16 T)` and `|Im| ≤ H`,
the selected peak keeps the full rate excess throughout `nearPeak`. -/
theorem peak_excess (T H D R V W x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hv : Γ ⊢[PRAAx] le one V) (hx : Γ ⊢[PRAAx] le x (two * D))
    (root : Γ ⊢[PRAAx] lt ((num 8 * T + one) * D) ((num 16 * T) * u))
    (hy : Γ ⊢[PRAAx] le v (H * D)) :
    let C := peakScale T H
    (Γ ⊢[PRAAx] leads C D x y u v) →
    (Γ ⊢[PRAAx] nearPeak C D R V W x) →
    (Γ ⊢[PRAAx] windowExceeds C one V W T D x y) := by
  intro C lead near
  have hi := peak_upper T H D R V W x hd hr hx near
  have lo := peak_lower T H D R V W x hd hr near
  have a : Γ ⊢[PRAAx] le (num 32 * T * v * v) (C * D * D) := by
    unfold C peakScale
    ipra_le 32 * 𝔞 T * (𝔞 H * 𝔞 D + 𝔞 v) * sl hy + (1 + 1024 * 𝔞 T) * 𝔞 D * 𝔞 D
  have e := center_excess C D T x y u v hd (by unfold C peakScale; ipra_le!)
    (by unfold C peakScale; ipra_le!) hx lead root a
  unfold windowExceeds
  ipra_le 𝔞 V * sl e + sl hv + 𝔞 C * 𝔞 D * (𝔞 x * sl lo + sl hx * sl hi + 2 * 𝔞 D * 𝔞 V)

private theorem tail_envelope (C P A D W V x : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two * D))
    (hw : Γ ⊢[PRAAx] le W (two * V))
    (ha : Γ ⊢[PRAAx] le A (P * (C + one))) :
    Γ ⊢[PRAAx] le (two * A * D * x * W + P * V * ad D x * ad D x + two * A * D * D * V)
      (two * A * D * D * W + P * V * ((one + num 6 * (C + one)) * D * D)) := by
  have h : Γ ⊢[PRAAx] le (ad D x * ad D x) (D * D) := by
    ipra_le 𝔞 x * sl hx with natEq (ad_sq (Γ := Γ) D x)
  ipra_le 2 * 𝔞 A * 𝔞 D * 𝔞 W * sl hx + 2 * 𝔞 A * 𝔞 D * 𝔞 D * sl hw +
    6 * 𝔞 D * 𝔞 D * 𝔞 V * sl ha + 𝔞 P * 𝔞 V * sl h

/-- Above the quadratic height cutoff `y^2 ≥ (1 + 6(C + 1)) D^2`, the Gaussian rate is `≤ -1`. -/
theorem quadratic_cutoff (C P A D W V x y : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two * D))
    (hw : Γ ⊢[PRAAx] le W (two * V))
    (ha : Γ ⊢[PRAAx] le A (P * (C + one)))
    (hy : Γ ⊢[PRAAx] le ((one + num 6 * (C + one)) * D * D) (y * y)) :
    Γ ⊢[PRAAx] le (two * A * D * x * W + P * V * ad D x * ad D x + two * A * D * D * V)
      (two * A * D * D * W + P * V * y * y) := by
  ipra_le sl (tail_envelope C P A D W V x hx hw ha) + 𝔞 P * 𝔞 V * sl hy

/-- Any excess `E` above the quadratic cutoff improves the rate bound by `P E / (2 A D^2)`. -/
theorem quadratic_excess (C P A D W V x y E : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two * D))
    (hw : Γ ⊢[PRAAx] le W (two * V))
    (ha : Γ ⊢[PRAAx] le A (P * (C + one)))
    (hy : Γ ⊢[PRAAx] le ((one + num 6 * (C + one)) * D * D + E) (y * y)) :
    Γ ⊢[PRAAx] le (two * A * D * x * W + P * V * ad D x * ad D x + two * A * D * D * V + P * V * E)
      (two * A * D * D * W + P * V * y * y) := by
  ipra_le sl (tail_envelope C P A D W V x hx hw ha) + 𝔞 P * 𝔞 V * sl hy

/-! ## Section 3: Quantitative Cluster `η/2` Real-Part Floor & Guaranteed Phase Window -/

def clusterPrecision (q H : PTm n) : PTm n := num 8 * intervalEtaDen q H * (q * q * q)
def phaseDriftThreshold (C H L : PTm n) : PTm n := num 8 * L * (two * C + H + num 3)

private theorem mul_ad_le (m a b B : PTm n)
    (h1 : Γ ⊢[PRAAx] le (m * a) (m * b + B)) (h2 : Γ ⊢[PRAAx] le (m * b) (m * a + B)) :
    Γ ⊢[PRAAx] le (m * ad a b) B := by
  ipra_cases (le_total a b) as [hle, hge] with [h1, h2]
  · have heq := eq_add_of_le hle
    ipra_le sl h2 with 𝔞 m * natEq hle - 𝔞 m * natEq heq
  · have heq := eq_add_of_le hge
    ipra_le sl h1 with 𝔞 m * natEq hge - 𝔞 m * natEq heq

theorem close_pair_l1 (D m x y u v : PTm n)
    (h : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v) :
    Γ ⊢[PRAAx] le (m * (ad x u + ad y v)) (two * D) := by
  have hx := mul_ad_le m x u D h.andE₁.andE₁ h.andE₁.andE₂
  have hy := mul_ad_le m y v D h.andE₂.andE₁ h.andE₂.andE₂
  ipra_le sl hx + sl hy

/-- At precision `m ≥ 8 · intervalEtaDen q H · q^3`, the Lipschitz variation is at most `η / 8`. -/
theorem lipschitz_eighth (q H D m x y u v D₀ N₀ Nd Dd : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (_hD₀ : Γ ⊢[PRAAx] le one D₀) (hm : Γ ⊢[PRAAx] le one m)
    (hη : Γ ⊢[PRAAx] le D₀ (intervalEtaDen q H * N₀))
    (hclose : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v)
    (hprec : Γ ⊢[PRAAx] le (clusterPrecision q H) m)
    (hclip : Γ ⊢[PRAAx] le (two * D * Nd) (q * q * q * (ad x u + ad y v) * Dd)) :
    Γ ⊢[PRAAx] le (num 8 * Nd * intervalEtaDen q H) Dd ⋏ le (num 8 * Nd * D₀) (N₀ * Dd) := by
  have h1 := close_pair_l1 D m x y u v hclose
  have g1 : Γ ⊢[PRAAx] le (num 8 * Nd * intervalEtaDen q H) Dd := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ hm (Common.one_le_mul _ _ Common.one_le_two hD))
    unfold clusterPrecision at hprec
    ipra_le 8 * 𝔞 (intervalEtaDen q H) * 𝔞 m * sl hclip +
      8 * 𝔞 (intervalEtaDen q H) * 𝔞 (q * q * q) * 𝔞 Dd * sl h1 +
      2 * 𝔞 D * 𝔞 Dd * sl hprec
  refine .andI g1 ?_
  ipra_le 8 * 𝔞 Nd * sl hη + 𝔞 N₀ * sl g1

/-- At precision `C m ≥ 8 L (2 C + H + 3)`, the total phase drift over length `L` is at most `1/8`. -/
theorem phase_drift_eighth (C D H V W m x y u v L : PTm n)
    (_hC : Γ ⊢[PRAAx] le one C) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] phaseClose C D H V W m x y u v)
    (hthr : Γ ⊢[PRAAx] le (phaseDriftThreshold C H L) (C * m)) :
    Γ ⊢[PRAAx] le (num 8 * L * ad (phaseSide C D V W x y v) (phaseSide C D V W u v y)) (C * D * D * V) := by
  have had := mul_ad_le m (phaseSide C D V W x y v) (phaseSide C D V W u v y)
    ((two * C + H + num 3) * D * D * V) h.andE₁ h.andE₂
  apply Common.mul_cancel_le hm
  unfold phaseDriftThreshold at hthr
  ipra_le 8 * 𝔞 L * sl had + 𝔞 D * 𝔞 D * 𝔞 V * sl hthr

/-- Combining `3/4` peak dominance with `η/8` Lipschitz loss and `1/8` phase drift yields `|Re| ≥ η/2`. -/
theorem cluster_real_part_floor (ηDen D₀ N₀ Nd Dd Np Dp Rstar Ri Dr : PTm n)
    (hD₀ : Γ ⊢[PRAAx] le one D₀) (hDd : Γ ⊢[PRAAx] le one Dd)
    (hDp : Γ ⊢[PRAAx] le one Dp) (_hDr : Γ ⊢[PRAAx] le one Dr)
    (hη : Γ ⊢[PRAAx] le D₀ (ηDen * N₀))
    (hnd : Γ ⊢[PRAAx] le (num 8 * Nd * D₀) (N₀ * Dd))
    (hnp : Γ ⊢[PRAAx] le (num 8 * Np) Dp)
    (hstar : Γ ⊢[PRAAx] le (num 3 * N₀ * Dr) (num 4 * D₀ * Rstar))
    (hdiff : Γ ⊢[PRAAx] le (Rstar * Dd * Dp * D₀) (Ri * Dd * Dp * D₀ + Nd * Dp * D₀ * Dr + Np * N₀ * Dd * Dr)) :
    Γ ⊢[PRAAx] le (N₀ * Dr) (two * D₀ * Ri) ⋏ le Dr (two * ηDen * Ri) := by
  have hN₀ : Γ ⊢[PRAAx] le one N₀ := by
    ipra_cases (lt_or_le zero N₀) as [pos, z] with [hD₀, hη]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hD₀ + sl hη + 𝔞 ηDen * sl z
  have g1 : Γ ⊢[PRAAx] le (N₀ * Dr) (two * D₀ * Ri) := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
      (Common.one_le_mul _ _ hDd (Common.one_le_mul _ _ hDp hD₀)))
    ipra_le 2 * 𝔞 Dd * 𝔞 Dp * 𝔞 D₀ * sl hstar +
      8 * 𝔞 D₀ * sl hdiff +
      𝔞 Dp * 𝔞 D₀ * 𝔞 Dr * sl hnd +
      𝔞 N₀ * 𝔞 Dd * 𝔞 D₀ * 𝔞 Dr * sl hnp
  refine .andI g1 ?_
  apply Common.mul_cancel_le hN₀
  ipra_le sl g1 + 2 * 𝔞 Ri * sl hη

/-- Guaranteed phase window: when `y / D > 1/16` and `32 Pπ ≤ L Qπ`, at least one full phase
interval `[2πk - 1/2, 2πk + 1/2]` lies inside the dilation window of length `L`. -/
theorem high_ordinate_phase_window_exists (D y Pπ Qπ L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one Pπ) (hQ : Γ ⊢[PRAAx] le one Qπ)
    (hy : Γ ⊢[PRAAx] lt D (num 16 * y))
    (hL : Γ ⊢[PRAAx] le (num 32 * Pπ) (L * Qπ)) :
    Γ ⊢[PRAAx] le one (phaseIntervalCount D y Pπ Qπ L) := by
  have hlow := phase_window_count_lower D y Pπ Qπ L hD hP hQ hy
  ipra_cases (lt_or_le zero (phaseIntervalCount D y Pπ Qπ L)) as [pos, z] with [hlow, hL]
  · exact pos
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl hlow + sl hL + 16 * 𝔞 Pπ * sl z

/-! ## Section 4: Signed Spectral Cluster-vs-Far/Tail Lower Bound & Unramified Prime-Excess Witness -/

/-- Signed sum over `M` modes partitioned by a `0–1` cluster indicator `C_ind`:
every cluster mode contributes at least `M_cl`, and every non-cluster mode contributes at most
`-E_far`. -/
theorem cluster_spectral_sum_lower (M : PTm n) (C_ind Re_pos Re_neg : PTm 2)
    (z xP xN M_cl E_far : PTm n)
    (hbit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 C_ind (var 0) (Syn.shift z)) one))
    (hcl : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ one) ⟶
      le (Syn.shift M_cl + inst2 Re_neg (var 0) (Syn.shift xN)) (inst2 Re_pos (var 0) (Syn.shift xP))))
    (hfar : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift E_far))) :
    Γ ⊢[PRAAx]
      le (ap2 (sumF C_ind) M z) M ⋏
      le (M_cl * ap2 (sumF C_ind) M z + ap2 (sumF Re_neg) M xN)
         (ap2 (sumF Re_pos) M xP + E_far * monus M (ap2 (sumF C_ind) M z)) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF C_ind) (var 0) (Syn.shift z)) (var 0) ⋏
    le (Syn.shift M_cl * ap2 (sumF C_ind) (var 0) (Syn.shift z) +
          ap2 (sumF Re_neg) (var 0) (Syn.shift xN))
       (ap2 (sumF Re_pos) (var 0) (Syn.shift xP) +
          Syn.shift E_far * monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P, Fm.subst_and, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      ipra_rw [sum_zero C_ind z, sum_zero Re_neg xN, sum_zero Re_pos xP, monus_self zero]
      exact .andI (le_refl _) (by ipra_le 0)
    · simp only [P, Fm.subst_and, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      have hcnt : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          le (ap2 (sumF C_ind) (var 0) (Syn.shift z)) (var 0) := Prf.hyp1.andE₁
      have hsum : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          le (Syn.shift M_cl * ap2 (sumF C_ind) (var 0) (Syn.shift z) +
                ap2 (sumF Re_neg) (var 0) (Syn.shift xN))
             (ap2 (sumF Re_pos) (var 0) (Syn.shift xP) +
                Syn.shift E_far * monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z))) := Prf.hyp1.andE₂
      have eC := sum_succ' (Γ := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) C_ind (var 0) (Syn.shift z)
      have eP := sum_succ' (Γ := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) Re_pos (var 0) (Syn.shift xP)
      have eN := sum_succ' (Γ := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) Re_neg (var 0) (Syn.shift xN)
      have hbi : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          le (inst2 C_ind (var 0) (Syn.shift z)) one :=
        (hbit.allOpen.wk.wk).impE Prf.hyp0
      have hlt0 : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift M) :=
        Prf.hyp0
      have hfar_o : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          lt (var 0) (Syn.shift M) ⟶ (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
            le (inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift E_far) :=
        hfar.allOpen.wk.wk
      have hcl_o : (lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          lt (var 0) (Syn.shift M) ⟶ (inst2 C_ind (var 0) (Syn.shift z) ≐ one) ⟶
            le (Syn.shift M_cl + inst2 Re_neg (var 0) (Syn.shift xN)) (inst2 Re_pos (var 0) (Syn.shift xP)) :=
        hcl.allOpen.wk.wk
      ipra_cases (zero_or_succ (inst2 C_ind (var 0) (Syn.shift z))) as [hc0, hcs]
        with [hcnt, hsum, eC, eP, eN, hbi, hlt0, hfar_o, hcl_o]
      · -- `C_ind(var 0) = 0`: far mode bounded by `E_far`.
        have hf := (hfar_o.impE hlt0).impE hc0
        have eC0 : _ ⊢[PRAAx] ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z) ≐
            ap2 (sumF C_ind) (var 0) (Syn.shift z) :=
          eC.eqTrans ((congrAdd (.eqRefl _) hc0).eqTrans (add_zero _))
        have hcnt' : _ ⊢[PRAAx] le (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) (succ (var 0)) :=
          le_congr eC0.eqSymm (.eqRefl _) (le_trans hcnt (le_succ_self _))
        have heq_old := eq_add_of_le hcnt
        have heq_new := eq_add_of_le hcnt'
        have hmon : _ ⊢[PRAAx]
            monus (succ (var 0)) (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) ≐
            monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z)) + one :=
          add_left_cancel (a := ap2 (sumF C_ind) (var 0) (Syn.shift z)) <|
            (congrAdd eC0.eqSymm (.eqRefl _)).eqTrans <|
            heq_new.eqSymm.eqTrans <|
            (congrSucc heq_old).eqTrans <|
            (add_succ _ _).eqSymm.eqTrans <|
            congrAdd (.eqRefl _) ((add_succ _ _).eqTrans (congrSucc (add_zero _))).eqSymm
        refine .andI hcnt' ?_
        let Δ0 : List (Fm PTm (n + 1)) :=
          (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ::
            lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
        have hsum_pos := le_trans hsum (le_add_right _ (inst2 Re_pos (var 0) (Syn.shift xP)))
        have hstep := le_trans (add_le_add_right (inst2 Re_neg (var 0) (Syn.shift xN)) hsum_pos)
          (add_le_add_left _ hf)
        have hL : Δ0 ⊢[PRAAx]
            (Syn.shift M_cl * ap2 (sumF C_ind) (var 0) (Syn.shift z) +
              ap2 (sumF Re_neg) (var 0) (Syn.shift xN)) +
              inst2 Re_neg (var 0) (Syn.shift xN) ≐
            Syn.shift M_cl * ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z) +
              ap2 (sumF Re_neg) (succ (var 0)) (Syn.shift xN) :=
          (add_assoc _ _ _).eqTrans <|
          congrAdd (congrMul (.eqRefl _) eC0.eqSymm) eN.eqSymm
        have hR : Δ0 ⊢[PRAAx]
            ((ap2 (sumF Re_pos) (var 0) (Syn.shift xP) +
                Syn.shift E_far * monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z))) +
              inst2 Re_pos (var 0) (Syn.shift xP)) + Syn.shift E_far ≐
            ap2 (sumF Re_pos) (succ (var 0)) (Syn.shift xP) +
              Syn.shift E_far * monus (succ (var 0)) (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) := by
          have h1 : Δ0 ⊢[PRAAx]
              Syn.shift E_far * monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z)) + Syn.shift E_far ≐
              Syn.shift E_far * monus (succ (var 0)) (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) :=
            (congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm).eqTrans <|
            (mul_add _ _ _).eqSymm.eqTrans <|
            congrMul (.eqRefl _) hmon.eqSymm
          exact
            (congrAdd (add_right_comm _ _ _) (.eqRefl _)).eqTrans <|
            (add_assoc _ _ _).eqTrans <|
            congrAdd eP.eqSymm h1
        exact le_congr hL hR hstep
      · -- `C_ind(var 0) = 1`: cluster mode contributes at least `M_cl`.
        have hc1 : _ ⊢[PRAAx] inst2 C_ind (var 0) (Syn.shift z) ≐ one :=
          le_antisymm hbi (Common.one_le_of_pos hcs)
        have hcl_i := (hcl_o.impE hlt0).impE hc1
        have eC1 : _ ⊢[PRAAx] ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z) ≐
            succ (ap2 (sumF C_ind) (var 0) (Syn.shift z)) :=
          eC.eqTrans ((congrAdd (.eqRefl _) hc1).eqTrans ((add_succ _ _).eqTrans (congrSucc (add_zero _))))
        have hcnt' : _ ⊢[PRAAx] le (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) (succ (var 0)) :=
          le_congr eC1.eqSymm (.eqRefl _) (Order.succ_le_succ hcnt)
        have hmon : _ ⊢[PRAAx] monus (succ (var 0)) (ap2 (sumF C_ind) (succ (var 0)) (Syn.shift z)) ≐
            monus (var 0) (ap2 (sumF C_ind) (var 0) (Syn.shift z)) :=
          (congrMonus (.eqRefl _) eC1).eqTrans (succ_monus_succ _ _)
        refine .andI hcnt' ?_
        ipra_le sl hsum + sl hcl_i with
          𝔞 (Syn.shift M_cl) * natEq eC1 + natEq eN - natEq eP - 𝔞 (Syn.shift E_far) * natEq hmon
  simpa only [P, Fm.subst_and, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem one_le_sum_of_mem (M a : PTm n) (C_ind : PTm 2) (z : PTm n)
    (ha : Γ ⊢[PRAAx] lt a M) (h1 : Γ ⊢[PRAAx] inst2 C_ind a z ≐ one) :
    Γ ⊢[PRAAx] le one (ap2 (sumF C_ind) M z) := by
  let P : Fm PTm (n + 1) :=
    lt (Syn.shift a) (var 0) ⟶ le one (ap2 (sumF C_ind) (var 0) (Syn.shift z))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M ⟨lt_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P, Fm.subst_imp, subst_lt, subst_le, subst_ap2, Syn.subst_var,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.inst_zero, Syn.subst_inst_shift]
      exact .impI (lt_zero_absurd _ Prf.hyp0)
    · simp only [P, Fm.subst_imp, subst_lt, subst_le, subst_ap2,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI (.impI ?_)
      let Δ : List (Fm PTm (n + 1)) :=
        lt (Syn.shift a) (succ (var 0)) :: lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have eC := sum_succ' (Γ := Δ) C_ind (var 0) (Syn.shift z)
      refine .orE (Order.lt_succ_cases (Prf.hyp0 : Δ ⊢[PRAAx] lt (Syn.shift a) (succ (var 0)))) ?_ ?_
      · have ih := (Prf.hyp2.wk : (lt (Syn.shift a) (var 0) :: Δ) ⊢[PRAAx] P).impE Prf.hyp0
        exact le_trans ih (le_congr (.eqRefl _) eC.wk.eqSymm (le_add_right _ _))
      · have hs : Γ.map Fm.shift ⊢[PRAAx] inst2 C_ind (Syn.shift a) (Syn.shift z) ≐ one := by
          have hsh := h1.shift
          simp only [Fm.shift, Fm.subst_eq] at hsh
          have hsub : Syn.subst (fun i => var i.succ) (inst2 C_ind a z) =
              inst2 C_ind (Syn.shift a) (Syn.shift z) := by
            simp only [inst2, Syn.shift, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> rfl
          rw [hsub] at hsh
          simpa only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hsh
        have he : ((Syn.shift a ≐ var 0) :: Δ) ⊢[PRAAx] inst2 C_ind (var 0) (Syn.shift z) ≐ one :=
          (congrInst2 C_ind Prf.hyp0.eqSymm (.eqRefl _)).eqTrans hs.wk.wk.wk.wk
        exact le_congr (.eqRefl one) (eC.wk.eqTrans (congrAdd (.eqRefl _) he)).eqSymm (le_add_left one _)
  simp only [P, Fm.subst_imp, subst_lt, subst_le, subst_ap2, Syn.subst_var,
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main.impE ha

/-- Nonempty cluster lower bound: if mode `a < M` lies in the cluster (e.g. `a = peak`),
then `M_cl + ∑ Re_neg ≤ ∑ Re_pos + E_far · (M ∸ 1)`. -/
theorem cluster_spectral_nonempty_lower (M a : PTm n) (C_ind Re_pos Re_neg : PTm 2)
    (z xP xN M_cl E_far : PTm n)
    (ha : Γ ⊢[PRAAx] lt a M) (h1 : Γ ⊢[PRAAx] inst2 C_ind a z ≐ one)
    (hbit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 C_ind (var 0) (Syn.shift z)) one))
    (hcl : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ one) ⟶
      le (Syn.shift M_cl + inst2 Re_neg (var 0) (Syn.shift xN)) (inst2 Re_pos (var 0) (Syn.shift xP))))
    (hfar : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift E_far))) :
    Γ ⊢[PRAAx] le (M_cl + ap2 (sumF Re_neg) M xN)
      (ap2 (sumF Re_pos) M xP + E_far * monus M one) := by
  have hsum := cluster_spectral_sum_lower M C_ind Re_pos Re_neg z xP xN M_cl E_far hbit hcl hfar
  have hS1 := one_le_sum_of_mem M a C_ind z ha h1
  have hS_le := hsum.andE₁
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans hS1 hS_le
  have hmon : Γ ⊢[PRAAx] le (monus M (ap2 (sumF C_ind) M z)) (monus M one) := by
    have e1 := eq_add_of_le hS_le
    have e2 := eq_add_of_le hM1
    ipra_le sl hS1 with natEq e2 - natEq e1
  have hcl_mono := mul_le_mul_left M_cl hS1
  have hfar_mono := mul_le_mul_left E_far hmon
  ipra_le sl hsum.andE₂ + sl hcl_mono + sl hfar_mono

/-- **Explicit-Formula Unramified First-Power Prime-Sum Lower Bound**:
combining `cluster_spectral_nonempty_lower`, an explicit-formula lower bound on the completed
prime-power sum, and `prime_power_completion_lower_transfer`, once `M_cl` covers
`B_target + E_far · (M ∸ 1) + E_tail + E_ram + E_higher`, the unramified first-power prime sum
satisfies `B_target ≤ S_unram_prime`. -/
theorem explicit_formula_unramified_prime_lower (M a : PTm n) (C_ind Re_pos Re_neg : PTm 2)
    (z xP xN M_cl E_far E_tail S_completed S_unram_prime E_ram S_higher E_higher B_target : PTm n)
    (ha : Γ ⊢[PRAAx] lt a M) (h1 : Γ ⊢[PRAAx] inst2 C_ind a z ≐ one)
    (hbit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 C_ind (var 0) (Syn.shift z)) one))
    (hcl : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ one) ⟶
      le (Syn.shift M_cl + inst2 Re_neg (var 0) (Syn.shift xN)) (inst2 Re_pos (var 0) (Syn.shift xP))))
    (hfar : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift E_far)))
    (hexp : Γ ⊢[PRAAx] le (ap2 (sumF Re_pos) M xP) (S_completed + ap2 (sumF Re_neg) M xN + E_tail))
    (hcomp : Γ ⊢[PRAAx] le S_completed (S_unram_prime + E_ram + S_higher))
    (hhigh : Γ ⊢[PRAAx] le S_higher E_higher)
    (hbudget : Γ ⊢[PRAAx] le (B_target + E_far * monus M one + E_tail + E_ram + E_higher) M_cl) :
    Γ ⊢[PRAAx] le B_target S_unram_prime := by
  have hspec := cluster_spectral_nonempty_lower M a C_ind Re_pos Re_neg z xP xN M_cl E_far
    ha h1 hbit hcl hfar
  ipra_le sl hspec + sl hexp + sl hcomp + sl hhigh + sl hbudget

/-- **End-to-End Gaussian Cluster Prime-Excess Witness Extraction**:
if the nonnegative dilation kernel `η` has total mass `≥ 1` over `u < U` and every active dilation
(`1 ≤ η(u)`) satisfies `B_target ≤ S_unram(u)`, then bounded search extracts a concrete dilation
`u_⋆ < U` with `1 ≤ η(u_⋆)` and `B_target ≤ S_unram(u_⋆)`. -/
theorem gaussian_cluster_prime_excess_witness (η S_unram : PTm 2) (U B_target xη xS : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (hpt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le one (inst2 η (var 0) (Syn.shift xη)) ⟶
      le (Syn.shift B_target) (inst2 S_unram (var 0) (Syn.shift xS)))) :
    let u_s := Search.mu (lowerWitnessTest η S_unram) U (pairT B_target (pairT xη xS))
    Γ ⊢[PRAAx] lt u_s U ⋏ le one (inst2 η u_s xη) ⋏ le B_target (inst2 S_unram u_s xS) := by
  have havg : Γ ⊢[PRAAx]
      le (B_target * ap2 (sumF η) U xη) (ap2 (sumF (mulBody η S_unram)) U (pairT xη xS)) := by
    let P : Fm PTm (n + 1) :=
      le (Syn.shift B_target * ap2 (sumF η) (var 0) (Syn.shift xη))
         (ap2 (sumF (mulBody η S_unram)) (var 0) (pairT (Syn.shift xη) (Syn.shift xS)))
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst U) := by
      refine qfIndUpTo U (le_QF _ _) ?_ ?_
      · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift]
        ipra_rw [sum_zero η xη, sum_zero (mulBody η S_unram) (pairT xη xS)]
        ipra_le 0
      · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let u := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) := lt u (Syn.shift U) :: P :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] P := Prf.hyp1
        have eL := sum_succ' (Γ := Δ) η u (Syn.shift xη)
        have eR := sum_succ' (Γ := Δ) (mulBody η S_unram) u (pairT (Syn.shift xη) (Syn.shift xS))
        have emul := inst2_mulBody (Γ := Δ) η S_unram u (Syn.shift xη) (Syn.shift xS)
        refine .orE (zero_or_succ (inst2 η u (Syn.shift xη))) ?_ ?_
        · let Δ0 : List (Fm PTm (n + 1)) := (inst2 η u (Syn.shift xη) ≐ zero) :: Δ
          have h0 : Δ0 ⊢[PRAAx] inst2 η u (Syn.shift xη) ≐ zero := Prf.hyp0
          ipra_le sl ih.wk with
            𝔞 (Syn.shift B_target) * natEq eL.wk - natEq eR.wk - natEq emul.wk +
            (𝔞 (Syn.shift B_target) - 𝔞 (inst2 S_unram u (Syn.shift xS))) * natEq h0
        · let Δ1 : List (Fm PTm (n + 1)) :=
            (inst2 η u (Syn.shift xη) ≐ succ (pred (inst2 η u (Syn.shift xη)))) :: Δ
          have h1 : Δ1 ⊢[PRAAx] le one (inst2 η u (Syn.shift xη)) := Common.one_le_of_pos Prf.hyp0
          have hB : Δ1 ⊢[PRAAx] le (Syn.shift B_target) (inst2 S_unram u (Syn.shift xS)) :=
            ((hpt.allOpen.wk.wk.wk : Δ1 ⊢[PRAAx] _).impE Prf.hyp1).impE h1
          have hmul := mul_le_mul_left (inst2 η u (Syn.shift xη)) hB
          ipra_le sl ih.wk + sl hmul with
            𝔞 (Syn.shift B_target) * natEq eL.wk - natEq eR.wk - natEq emul.wk
    simpa only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using main
  exact dilation_avg_lower_witness η S_unram U B_target xη xS hpos havg

end LeanProofs.IPRA.AnalyticNumberTheory.GaussianClusterPrimeExcess
