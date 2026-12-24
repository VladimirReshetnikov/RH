import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Filtered-Power Probe Depth, Joint Cone Saturation, and Tangent Localization

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 16 (`A lower bound for the increment from the filtered power`,
`main.tex` lines 9085–9978):

1. **Section 1 — Convex Difference Quotient & Joint Cone Saturation (`t:jointprobe`, `t:jointcone`)**:
   - `convex_secant_lower_bound`: cleared-denominator convexity secant inequality giving
     `(λ - c) * D_plus ≤ sigma_c * E_λ` from the forward secant at `c` and a slope floor.
   - `read_truncation_monus_eq_meet`: `λ s ∸ (λ s ∸ f_a) = min(λ s, f_a)`.
   - `joint_cone_coordinate_lower`: subtracting the per-coordinate excess `∑(λ s ∸ f_a)` from
     the common-profile lower bound yields the joint cone lower bound `∑ min(λ s, f_a)`.
   - `cone_truncation_arc_removal`: outside the small arc `λ s < L₀`, `f_a ≤ L₀` implies
     `min(λ s, f_a) = f_a`.

2. **Section 2 — Quadratic Chord Gap & Tilted Affine Graded Ideal (`t:chordgap`, `D_i / N_i`)**:
   - `quadratic_chord_gap_lower`: for `|t - t₀| ≥ w₀` with `|t₀ - a₀| ≤ δ`, `|t₀ - b₀| ≤ δ`, and
     `δ + m ≤ w₀`, we have `η m² ≤ η |t - a₀| |t - b₀|`.
   - `affine_lower_part_additive`: exact additivity of the nonnegative affine core `A₀ s + i C_ℓ`.
   - `tilt_loss_additive`: exact additivity of the downward tilt `2 κ T₀ s + κ r`.
   - `tilt_loss_region_cap`: on `s ≤ q k` and `r ≤ T₀ s`, `κ(2 T₀ s + r) ≤ 3 κ T₀ q k`.
   - `graded_ideal_convolution_D`: `D_i D_j ⊂ D_{i+j}` under infimal convolution.
   - `graded_ideal_convolution_N`: `N_i D_j ⊂ N_{i+j}` under infimal convolution.
   - `shallow_product_forces_shallow_factors`: a shallow sum of two `D`-profiles forces both
     factors to be shallow.
   - `two_expression_join_in_ideal`: combining a minimum of starred profiles with an alternate
     remainder bound via `join` establishes membership in `N_i`.

3. **Section 3 — Starred/Remainder Representatives & Filtered Multiplication (`t:star`, `t:rem`,
   `t:loc`, `t:retained-local`)**:
   - `star_rem_split_meet_eq`: `min(f_z^*, f_z^{rem}) = f_z` for the symmetric penalty split.
   - `rem_profile_inner_window_lower`: inside the half-window `dist + half_win ≤ win`,
     `f_z^{rem} ≥ f_z + pen * half_win`.
   - `shallow_star_confines_to_window`: if `f_z^* < ℓ + ζ` while `f_z ≥ ℓ + gap` with `ζ < gap`
     whenever `dist ≥ w₀`, then `dist < w₀`.
   - `first_weight_cross_diff_identity`: `|i t_x - (t_x + (i - 1) t_y)| = (i - 1) |t_x - t_y|`.
   - `four_pred_le_sq`: `4 i' ≤ (i' + 1)²` for every natural `i'`.
   - `filtered_mul_weight_within_tolerance`: cleared-denominator form of
     `|s_x / s - 1/i| ≤ w₀ / 2` from `|t_x - t_y| ≤ 2 w₀` and `i ≤ s`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerProbeDepthAndTangentLocalization

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_congr absd_triangle absd_shift_eq absd_scale_eq)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join join_left join_right le_join_left le_join_right join_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem le_meet_local {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] le c a) (hb : Γ ⊢[PRAAx] le c b) :
    Γ ⊢[PRAAx] le c (meet a b) :=
  .orE (le_total a b)
    (le_congr (.eqRefl c) (meet_left Prf.hyp0).eqSymm ha.wk)
    (le_congr (.eqRefl c) (meet_right Prf.hyp0).eqSymm hb.wk)

-- ============================================================================
-- Section 1: Convex difference quotient & joint cone saturation
-- ============================================================================

/-- Cleared-denominator convexity secant lower bound (`main.tex` §16.2, eq. `t:jointprobe`):
from the secant inequality `sigma_c * E_c + (λ - c) * deltaE ≤ sigma_c * E_λ` and the
slope lower bound `D_plus ≤ deltaE`, nonnegativity of `E_c` yields
`(λ - c) * D_plus ≤ sigma_c * E_λ`. -/
theorem convex_secant_lower_bound {sigma_c E_c lam c deltaE E_lam D_plus : PTm n}
    (hsecant : Γ ⊢[PRAAx] le (sigma_c * E_c + monus lam c * deltaE) (sigma_c * E_lam))
    (hslope : Γ ⊢[PRAAx] le D_plus deltaE) :
    Γ ⊢[PRAAx] le (monus lam c * D_plus) (sigma_c * E_lam) := by
  have h1 : Γ ⊢[PRAAx] le (monus lam c * D_plus) (monus lam c * deltaE) :=
    mul_le_mul_left (monus lam c) hslope
  have h2 : Γ ⊢[PRAAx] le (monus lam c * deltaE) (sigma_c * E_c + monus lam c * deltaE) :=
    le_add_left _ _
  exact le_trans (le_trans h1 h2) hsecant

/-- Exact identity `λ s ∸ (λ s ∸ f_a) = min(λ s, f_a)` (`main.tex` §16.2, end of
Proposition `t:jointcone`). -/
theorem read_truncation_monus_eq_meet (lam_s f_a : PTm n) :
    Γ ⊢[PRAAx] monus lam_s (monus lam_s f_a) ≐ meet lam_s f_a := by
  refine .orE (le_total lam_s f_a) ?_ ?_
  · have hle : (le lam_s f_a :: Γ) ⊢[PRAAx] le lam_s f_a := Prf.hyp0
    have hz : (le lam_s f_a :: Γ) ⊢[PRAAx] monus lam_s f_a ≐ zero := hle
    have hlhs : (le lam_s f_a :: Γ) ⊢[PRAAx] monus lam_s (monus lam_s f_a) ≐ lam_s :=
      (congrMonus (.eqRefl lam_s) hz).eqTrans (monus_zero lam_s)
    exact hlhs.eqTrans (meet_left hle).eqSymm
  · have hle : (le f_a lam_s :: Γ) ⊢[PRAAx] le f_a lam_s := Prf.hyp0
    have hsplit : (le f_a lam_s :: Γ) ⊢[PRAAx] lam_s ≐ f_a + monus lam_s f_a :=
      eq_add_of_le hle
    have hlhs : (le f_a lam_s :: Γ) ⊢[PRAAx] monus lam_s (monus lam_s f_a) ≐ f_a :=
      (congrMonus hsplit (.eqRefl (monus lam_s f_a))).eqTrans (add_monus f_a (monus lam_s f_a))
    exact hlhs.eqTrans (meet_right hle).eqSymm

/-- Coordinate profile lowering in the upper cone (`main.tex` §16.2, Proposition `t:jointcone`):
subtracting the excess `∑(λ s ∸ f_a)` from the common-profile lower bound yields the joint
lower bound with `∑ min(λ s, f_a)`. -/
theorem joint_cone_coordinate_lower
    {target_base common_inc err joint_inc joint_diff sum_meet sum_excess sum_lam_s : PTm n}
    (hbase : Γ ⊢[PRAAx] le target_base (common_inc + err))
    (hstep : Γ ⊢[PRAAx] le common_inc (joint_inc + joint_diff))
    (hdiff : Γ ⊢[PRAAx] le joint_diff sum_excess)
    (hsplit : Γ ⊢[PRAAx] sum_meet + sum_excess ≐ sum_lam_s) :
    Γ ⊢[PRAAx] le (target_base + sum_meet) (joint_inc + sum_lam_s + err) := by
  have h1 : Γ ⊢[PRAAx] le common_inc (joint_inc + sum_excess) :=
    le_trans hstep (add_le_add_left joint_inc hdiff)
  have h2 : Γ ⊢[PRAAx] le target_base (joint_inc + sum_excess + err) :=
    le_trans hbase (add_le_add_right err h1)
  have h3 : Γ ⊢[PRAAx] le (target_base + sum_meet) (joint_inc + sum_excess + err + sum_meet) :=
    add_le_add_right sum_meet h2
  have hrearr : Γ ⊢[PRAAx]
      joint_inc + sum_excess + err + sum_meet ≐ joint_inc + (sum_meet + sum_excess) + err := by
    ipra_ring
  have hrhs : Γ ⊢[PRAAx]
      joint_inc + (sum_meet + sum_excess) + err ≐ joint_inc + sum_lam_s + err :=
    congrAdd (congrAdd (.eqRefl joint_inc) hsplit) (.eqRefl err)
  exact le_congr (.eqRefl _) (hrearr.eqTrans hrhs) h3

/-- Removing the `λ s` truncation off the small arc `0 < s < L₀ / λ` (`main.tex` §16.2):
whenever `f_a ≤ L₀ ≤ λ s`, we have `min(λ s, f_a) = f_a`. -/
theorem cone_truncation_arc_removal {f_a L0 lam s : PTm n}
    (hf : Γ ⊢[PRAAx] le f_a L0)
    (harc : Γ ⊢[PRAAx] le L0 (lam * s)) :
    Γ ⊢[PRAAx] meet (lam * s) f_a ≐ f_a :=
  meet_right (le_trans hf harc)

-- ============================================================================
-- Section 2: Quadratic chord gap & tilted affine graded ideal
-- ============================================================================

/-- Quadratic chord gap lower bound (`main.tex` §16.3.1, eq. `t:chordgap`):
if `|t - t₀| ≥ w₀`, `|t₀ - a₀| ≤ δ`, `|t₀ - b₀| ≤ δ`, and `δ + m ≤ w₀`, then
`η * m² ≤ η * |t - a₀| * |t - b₀|`. -/
theorem quadratic_chord_gap_lower {t t0 a0 b0 w0 delta m eta : PTm n}
    (hfar : Γ ⊢[PRAAx] le w0 (absd t t0))
    (ha : Γ ⊢[PRAAx] le (absd t0 a0) delta)
    (hb : Γ ⊢[PRAAx] le (absd t0 b0) delta)
    (hgap : Γ ⊢[PRAAx] le (delta + m) w0) :
    Γ ⊢[PRAAx] le (eta * (m * m)) (eta * (absd t a0 * absd t b0)) := by
  have hma : Γ ⊢[PRAAx] le m (absd t a0) := by
    have htri : Γ ⊢[PRAAx] le (absd t t0) (absd t a0 + absd a0 t0) :=
      absd_triangle t a0 t0
    have hsym : Γ ⊢[PRAAx] absd a0 t0 ≐ absd t0 a0 := absd_symm a0 t0
    have hsum : Γ ⊢[PRAAx] le (absd t t0) (absd t a0 + delta) :=
      le_trans (le_congr (.eqRefl _) (congrAdd (.eqRefl _) hsym) htri)
        (add_le_add_left (absd t a0) ha)
    have hchain : Γ ⊢[PRAAx] le (m + delta) (absd t a0 + delta) :=
      le_congr (add_comm delta m) (.eqRefl _) (le_trans (le_trans hgap hfar) hsum)
    exact le_of_add_le_add_right (c := delta) hchain
  have hmb : Γ ⊢[PRAAx] le m (absd t b0) := by
    have htri : Γ ⊢[PRAAx] le (absd t t0) (absd t b0 + absd b0 t0) :=
      absd_triangle t b0 t0
    have hsym : Γ ⊢[PRAAx] absd b0 t0 ≐ absd t0 b0 := absd_symm b0 t0
    have hsum : Γ ⊢[PRAAx] le (absd t t0) (absd t b0 + delta) :=
      le_trans (le_congr (.eqRefl _) (congrAdd (.eqRefl _) hsym) htri)
        (add_le_add_left (absd t b0) hb)
    have hchain : Γ ⊢[PRAAx] le (m + delta) (absd t b0 + delta) :=
      le_congr (add_comm delta m) (.eqRefl _) (le_trans (le_trans hgap hfar) hsum)
    exact le_of_add_le_add_right (c := delta) hchain
  have hprod : Γ ⊢[PRAAx] le (m * m) (absd t a0 * absd t b0) :=
    le_trans (mul_le_mul_left m hmb) (mul_le_mul_right (absd t b0) hma)
  exact mul_le_mul_left eta hprod

/-- Exact additivity of the affine core `A₀ * s + i * C_ℓ` under `(i, s)` addition
(`main.tex` §16.3.1). -/
theorem affine_lower_part_additive (A0 C_ell i1 i2 s1 s2 : PTm n) :
    Γ ⊢[PRAAx]
      (A0 * s1 + i1 * C_ell) + (A0 * s2 + i2 * C_ell)
        ≐ A0 * (s1 + s2) + (i1 + i2) * C_ell := by
  ipra_ring

/-- Exact additivity of the downward tilt `κ * (2 * T₀ * s + r)` under `(s, r)` addition
(`main.tex` §16.3.1). -/
theorem tilt_loss_additive (kappa T0 s1 s2 r1 r2 : PTm n) :
    Γ ⊢[PRAAx]
      kappa * (num 2 * T0 * s1 + r1) + kappa * (num 2 * T0 * s2 + r2)
        ≐ kappa * (num 2 * T0 * (s1 + s2) + (r1 + r2)) := by
  ipra_ring

/-- Regional bound on the downward tilt (`main.tex` §16.3.1):
if `s ≤ q k` and `r ≤ T₀ s`, then `κ (2 T₀ s + r) ≤ 3 κ T₀ q k`. -/
theorem tilt_loss_region_cap {kappa T0 q k s r : PTm n}
    (hs : Γ ⊢[PRAAx] le s (q * k))
    (hr : Γ ⊢[PRAAx] le r (T0 * s)) :
    Γ ⊢[PRAAx] le (kappa * (num 2 * T0 * s + r)) (num 3 * kappa * T0 * q * k) := by
  have h1 : Γ ⊢[PRAAx] le (num 2 * T0 * s + r) (num 2 * T0 * s + T0 * s) :=
    add_le_add_left (num 2 * T0 * s) hr
  have h2eq : Γ ⊢[PRAAx] num 2 * T0 * s + T0 * s ≐ num 3 * T0 * s := by
    ipra_ring
  have h2 : Γ ⊢[PRAAx] le (num 2 * T0 * s + r) (num 3 * T0 * s) :=
    le_congr (.eqRefl _) h2eq h1
  have h3 : Γ ⊢[PRAAx] le (num 3 * T0 * s) (num 3 * T0 * (q * k)) :=
    mul_le_mul_left (num 3 * T0) hs
  have h4 : Γ ⊢[PRAAx] le (kappa * (num 2 * T0 * s + r)) (kappa * (num 3 * T0 * (q * k))) :=
    mul_le_mul_left kappa (le_trans h2 h3)
  have h5eq : Γ ⊢[PRAAx] kappa * (num 3 * T0 * (q * k)) ≐ num 3 * kappa * T0 * q * k := by
    ipra_ring
  exact le_congr (.eqRefl _) h5eq h4

/-- Closure of the graded algebra `D_i` under infimal convolution (`D_i D_j ⊂ D_{i+j}`,
`main.tex` §16.3.1). -/
theorem graded_ideal_convolution_D {ell1 ell2 ell12 f1 f2 : PTm n}
    (h1 : Γ ⊢[PRAAx] le ell1 f1)
    (h2 : Γ ⊢[PRAAx] le ell2 f2)
    (hadd : Γ ⊢[PRAAx] ell12 ≐ ell1 + ell2) :
    Γ ⊢[PRAAx] le ell12 (f1 + f2) :=
  le_congr hadd.eqSymm (.eqRefl _) (le_trans (add_le_add_right ell2 h1) (add_le_add_left f1 h2))

/-- Ideal property `N_i D_j ⊂ N_{i+j}` under infimal convolution (`main.tex` §16.3.1). -/
theorem graded_ideal_convolution_N {ell1 ell2 ell12 zeta f1 f2 : PTm n}
    (h1 : Γ ⊢[PRAAx] le (ell1 + zeta) f1)
    (h2 : Γ ⊢[PRAAx] le ell2 f2)
    (hadd : Γ ⊢[PRAAx] ell12 ≐ ell1 + ell2) :
    Γ ⊢[PRAAx] le (ell12 + zeta) (f1 + f2) := by
  have hsum : Γ ⊢[PRAAx] le ((ell1 + zeta) + ell2) (f1 + f2) :=
    le_trans (add_le_add_right ell2 h1) (add_le_add_left f1 h2)
  have hlhs : Γ ⊢[PRAAx] (ell1 + zeta) + ell2 ≐ ell12 + zeta := by
    have hrearr : Γ ⊢[PRAAx] (ell1 + zeta) + ell2 ≐ (ell1 + ell2) + zeta := by ipra_ring
    exact hrearr.eqTrans (congrAdd hadd.eqSymm (.eqRefl zeta))
  exact le_congr hlhs (.eqRefl _) hsum

/-- Observation 1 of `main.tex` §16.3.1: if a product profile `f₁ + f₂` with `f₁ ≥ ℓ₁` and
`f₂ ≥ ℓ₂` is shallow (`f₁ + f₂ < ℓ₁ + ℓ₂ + ζ`), then both factor profiles are shallow. -/
theorem shallow_product_forces_shallow_factors {ell1 ell2 zeta f1 f2 : PTm n}
    (h1 : Γ ⊢[PRAAx] le ell1 f1)
    (h2 : Γ ⊢[PRAAx] le ell2 f2)
    (hsh : Γ ⊢[PRAAx] lt (f1 + f2) (ell1 + ell2 + zeta)) :
    Γ ⊢[PRAAx] lt f1 (ell1 + zeta) ⋏ lt f2 (ell2 + zeta) := by
  refine .andI ?_ ?_
  · refine .orE (lt_or_le f1 (ell1 + zeta)) Prf.hyp0 ?_
    have hge : (le (ell1 + zeta) f1 :: Γ) ⊢[PRAAx] le (ell1 + ell2 + zeta) (f1 + f2) := by
      have ha : (le (ell1 + zeta) f1 :: Γ) ⊢[PRAAx] le ((ell1 + zeta) + ell2) (f1 + f2) :=
        le_trans (add_le_add_right ell2 Prf.hyp0) (add_le_add_left f1 h2.wk)
      have hrearr : (le (ell1 + zeta) f1 :: Γ) ⊢[PRAAx]
          (ell1 + zeta) + ell2 ≐ ell1 + ell2 + zeta := by ipra_ring
      exact le_congr hrearr (.eqRefl _) ha
    have hbad : (le (ell1 + zeta) f1 :: Γ) ⊢[PRAAx] lt (f1 + f2) (f1 + f2) :=
      lt_of_lt_of_le hsh.wk hge
    exact lt_irrefl _ _ hbad
  · refine .orE (lt_or_le f2 (ell2 + zeta)) Prf.hyp0 ?_
    have hge : (le (ell2 + zeta) f2 :: Γ) ⊢[PRAAx] le (ell1 + ell2 + zeta) (f1 + f2) := by
      have ha : (le (ell2 + zeta) f2 :: Γ) ⊢[PRAAx] le (ell1 + (ell2 + zeta)) (f1 + f2) :=
        le_trans (add_le_add_right (ell2 + zeta) h1.wk) (add_le_add_left f1 Prf.hyp0)
      have hrearr : (le (ell2 + zeta) f2 :: Γ) ⊢[PRAAx]
          ell1 + (ell2 + zeta) ≐ ell1 + ell2 + zeta := by ipra_ring
      exact le_congr hrearr (.eqRefl _) ha
    have hbad : (le (ell2 + zeta) f2 :: Γ) ⊢[PRAAx] lt (f1 + f2) (f1 + f2) :=
      lt_of_lt_of_le hsh.wk hge
    exact lt_irrefl _ _ hbad

/-- Observation 2 of `main.tex` §16.3.1: combining the minimum of two profiles with an
alternate expression via `join` proves membership in `N_i` whenever either the alternate
expression or both summands reach `ℓ + ζ`. -/
theorem two_expression_join_in_ideal {ell zeta f1 f2 f_alt : PTm n}
    (hcases : Γ ⊢[PRAAx] le (ell + zeta) f_alt ⋎ (le (ell + zeta) f1 ⋏ le (ell + zeta) f2)) :
    Γ ⊢[PRAAx] le (ell + zeta) (join (meet f1 f2) f_alt) :=
  .orE hcases
    (le_trans Prf.hyp0 (le_join_right (meet f1 f2) f_alt))
    (le_trans (le_meet_local (.andE₁ Prf.hyp0) (.andE₂ Prf.hyp0))
      (le_join_left (meet f1 f2) f_alt))

-- ============================================================================
-- Section 3: Starred/remainder split & filtered multiplication weights
-- ============================================================================

/-- Exact minimum identity for the starred/remainder split (`main.tex` §16.3.2,
eqs. `t:star` and `t:rem`): `min(f_z + pen * (dist ∸ win), f_z + pen * (win ∸ dist)) = f_z`. -/
theorem star_rem_split_meet_eq (f_z pen dist win : PTm n) :
    Γ ⊢[PRAAx] meet (f_z + pen * monus dist win) (f_z + pen * monus win dist) ≐ f_z := by
  refine .orE (le_total dist win) ?_ ?_
  · have hz : (le dist win :: Γ) ⊢[PRAAx] monus dist win ≐ zero := Prf.hyp0
    have hlhs : (le dist win :: Γ) ⊢[PRAAx] f_z + pen * monus dist win ≐ f_z :=
      (congrAdd (.eqRefl f_z) ((congrMul (.eqRefl pen) hz).eqTrans (mul_zero pen))).eqTrans
        (add_zero f_z)
    have hle : (le dist win :: Γ) ⊢[PRAAx]
        le (f_z + pen * monus dist win) (f_z + pen * monus win dist) :=
      le_congr hlhs.eqSymm (.eqRefl _) (le_add_right f_z (pen * monus win dist))
    exact (meet_left hle).eqTrans hlhs
  · have hz : (le win dist :: Γ) ⊢[PRAAx] monus win dist ≐ zero := Prf.hyp0
    have hrhs : (le win dist :: Γ) ⊢[PRAAx] f_z + pen * monus win dist ≐ f_z :=
      (congrAdd (.eqRefl f_z) ((congrMul (.eqRefl pen) hz).eqTrans (mul_zero pen))).eqTrans
        (add_zero f_z)
    have hle : (le win dist :: Γ) ⊢[PRAAx]
        le (f_z + pen * monus win dist) (f_z + pen * monus dist win) :=
      le_congr hrhs.eqSymm (.eqRefl _) (le_add_right f_z (pen * monus dist win))
    exact (meet_right hle).eqTrans hrhs

/-- Inner-window lower bound on the remainder profile (`main.tex` §16.3.2, eq. `t:rem`):
if `dist + half_win ≤ win`, then `f_z + pen * half_win ≤ f_z + pen * (win ∸ dist)`. -/
theorem rem_profile_inner_window_lower {f_z pen dist half_win win : PTm n}
    (hwin : Γ ⊢[PRAAx] le (dist + half_win) win) :
    Γ ⊢[PRAAx] le (f_z + pen * half_win) (f_z + pen * monus win dist) := by
  have hd : Γ ⊢[PRAAx] le dist win := le_trans (le_add_right dist half_win) hwin
  have h1 : Γ ⊢[PRAAx] le (dist + half_win) (dist + monus win dist) :=
    le_congr (.eqRefl _) (eq_add_of_le hd) hwin
  have hhalf : Γ ⊢[PRAAx] le half_win (monus win dist) :=
    le_of_add_le_add_right (c := dist)
      (le_congr (add_comm dist half_win) (add_comm dist (monus win dist)) h1)
  exact add_le_add_left f_z (mul_le_mul_left pen hhalf)

/-- Localization claim (`main.tex` §16.3.2, Claim `t:loc`):
if `f_z^* < ℓ + ζ`, `f_z^* ≥ f_z`, and whenever `dist ≥ w₀` we have `f_z ≥ ℓ + gap` with
`ζ ≤ gap`, then `dist < w₀`. -/
theorem shallow_star_confines_to_window {f_star f_z ell zeta gap dist w0 : PTm n}
    (hsh : Γ ⊢[PRAAx] lt f_star (ell + zeta))
    (hdom : Γ ⊢[PRAAx] le f_z f_star)
    (hchord : Γ ⊢[PRAAx] le w0 dist ⟶ le (ell + gap) f_z)
    (hgap : Γ ⊢[PRAAx] le zeta gap) :
    Γ ⊢[PRAAx] lt dist w0 := by
  refine .orE (lt_or_le dist w0) Prf.hyp0 ?_
  have hfz : (le w0 dist :: Γ) ⊢[PRAAx] le (ell + gap) f_z := .impE hchord.wk Prf.hyp0
  have hge : (le w0 dist :: Γ) ⊢[PRAAx] le (ell + zeta) f_star :=
    le_trans (add_le_add_left ell hgap.wk) (le_trans hfz hdom.wk)
  exact lt_irrefl _ _ (lt_of_lt_of_le hsh.wk hge)

/-- Exact cross-difference identity for the first factor weight in filtered multiplication
(`main.tex` §16.3.3, after eq. `t:retained-local`):
`|(i' + 1) t_x - (t_x + i' t_y)| = i' |t_x - t_y|`. -/
theorem first_weight_cross_diff_identity (i' t_x t_y : PTm n) :
    Γ ⊢[PRAAx] absd (succ i' * t_x) (t_x + i' * t_y) ≐ i' * absd t_x t_y := by
  have hmul : Γ ⊢[PRAAx] succ i' * t_x ≐ i' * t_x + t_x := succ_mul i' t_x
  have hcomm : Γ ⊢[PRAAx] t_x + i' * t_y ≐ i' * t_y + t_x := add_comm t_x (i' * t_y)
  exact (absd_congr hmul hcomm).eqTrans
    ((absd_shift_eq (i' * t_x) (i' * t_y) t_x).eqTrans (absd_scale_eq i' t_x t_y))

/-- Elementary quadratic inequality `4 i' ≤ (i' + 1)²` (equivalently `(i - 1)/i² ≤ 1/4`
for `i = i' + 1 ≥ 1`, `main.tex` §16.3.3). -/
theorem four_pred_le_sq (i' : PTm n) :
    Γ ⊢[PRAAx] le (num 4 * i') (succ i' * succ i') := by
  refine .orE (le_total i' zero) ?_ ?_
  · have hz : (le i' zero :: Γ) ⊢[PRAAx] i' ≐ zero :=
      le_antisymm Prf.hyp0 (zero_le i')
    have hl : (le i' zero :: Γ) ⊢[PRAAx] num 4 * i' ≐ zero :=
      (congrMul (.eqRefl (num 4)) hz).eqTrans (mul_zero (num 4))
    exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)
  · refine .orE (lt_or_le zero i') ?_ ?_
    · have h1 : (lt zero i' :: le zero i' :: Γ) ⊢[PRAAx] le one i' := Prf.hyp0
      let d : PTm n := monus i' one
      have hsplit : (lt zero i' :: le zero i' :: Γ) ⊢[PRAAx] i' ≐ one + d :=
        eq_add_of_le h1
      have hl : (lt zero i' :: le zero i' :: Γ) ⊢[PRAAx]
          num 4 * i' ≐ num 4 * (one + d) :=
        congrMul (.eqRefl (num 4)) hsplit
      have hr : (lt zero i' :: le zero i' :: Γ) ⊢[PRAAx]
          succ i' * succ i' ≐ succ (one + d) * succ (one + d) :=
        congrMul (congrSucc hsplit) (congrSucc hsplit)
      have hdiff : (lt zero i' :: le zero i' :: Γ) ⊢[PRAAx]
          succ (one + d) * succ (one + d) ≐ num 4 * (one + d) + d * d := by
        ipra_ring
      exact le_congr hl.eqSymm (hr.eqTrans hdiff).eqSymm
        (le_add_right (num 4 * (one + d)) (d * d))
    · have hz : (le i' zero :: le zero i' :: Γ) ⊢[PRAAx] i' ≐ zero :=
        le_antisymm Prf.hyp0 (zero_le i')
      have hl : (le i' zero :: le zero i' :: Γ) ⊢[PRAAx] num 4 * i' ≐ zero :=
        (congrMul (.eqRefl (num 4)) hz).eqTrans (mul_zero (num 4))
      exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)

/-- Cleared-denominator tolerance bound for the first factor weight in filtered
multiplication (`main.tex` §16.3.3, after eq. `t:retained-local`):
if `|t_x - t_y| ≤ 2 w₀` and `i = i' + 1 ≤ s` (so `t_bar = s / i ≥ 1`), then
`2 |i t_x - (t_x + i' t_y)| ≤ i s w₀`, i.e., `|s_x / s - 1/i| ≤ w₀ / 2`. -/
theorem filtered_mul_weight_within_tolerance {i' t_x t_y s w0 : PTm n}
    (hdist : Γ ⊢[PRAAx] le (absd t_x t_y) (num 2 * w0))
    (hs : Γ ⊢[PRAAx] le (succ i') s) :
    Γ ⊢[PRAAx] le (num 2 * absd (succ i' * t_x) (t_x + i' * t_y)) (succ i' * s * w0) := by
  have hid : Γ ⊢[PRAAx] absd (succ i' * t_x) (t_x + i' * t_y) ≐ i' * absd t_x t_y :=
    first_weight_cross_diff_identity i' t_x t_y
  have h1 : Γ ⊢[PRAAx]
      le (num 2 * absd (succ i' * t_x) (t_x + i' * t_y))
         (num 2 * (i' * (num 2 * w0))) :=
    le_congr (congrMul (.eqRefl (num 2)) hid.eqSymm) (.eqRefl _)
      (mul_le_mul_left (num 2) (mul_le_mul_left i' hdist))
  have h2eq : Γ ⊢[PRAAx] num 2 * (i' * (num 2 * w0)) ≐ (num 4 * i') * w0 := by
    ipra_ring
  have h2 : Γ ⊢[PRAAx] le ((num 4 * i') * w0) ((succ i' * succ i') * w0) :=
    mul_le_mul_right w0 (four_pred_le_sq i')
  have h3 : Γ ⊢[PRAAx] le ((succ i' * succ i') * w0) ((succ i' * s) * w0) :=
    mul_le_mul_right w0 (mul_le_mul_left (succ i') hs)
  exact le_trans (le_congr (.eqRefl _) h2eq h1) (le_trans h2 h3)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerProbeDepthAndTangentLocalization
