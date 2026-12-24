import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Sensor Extraction, Bini Shared-Index Interpolation, and Digit Birth Increments

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Sections 11–12 (`From prime excess to exact copies` and `Multiplicity and the
contribution of one digit`, `main.tex` lines 6227–7133):

1. **Section 1 — Low/High Sensor Frobenius Scaling & Box Injectivity (§11.1–11.3, `r:catalystlower`)**:
   - `frobenius_scale_cross_identity`: cleared-denominator identity `(p σ)(l s) = (l σ)(p s)`.
   - `frobenius_scale_closeness_transfer`: `|l s - σ S_i| ≤ ρ` implies
     `|p σ (l s) - p σ (σ S_i)| ≤ p σ ρ`.
   - `box_norm_injectivity_mod_prime`: for `0 < diff_norm ≤ box_bound < ℓ`,
     `rem diff_norm ℓ = diff_norm > 0` (the split prime `ℓ` separates all distinct box elements).
   - `catalyst_pressure_lower_from_wire`: from `wire_val ≤ C_res + frob_err` and
     `C_res + C_dum ≤ C_geom`, derive `wire_val ≤ (C_geom ∸ C_dum) + frob_err`.

2. **Section 2 — Bini Shared-Index Interpolation & Three-Clause Catalyst Read (§11.3)**:
   - `catalyst_three_clause_linear_identity`: `z' = z + c w` gives `z' + c Y = c (w + Y) + z`.
   - `three_clause_read_min_lower`: a common lower bound on three clauses `f, g, V` bounds
     `min(min(f, g), V)`.
   - `enlarged_box_contains_translate`: `z ≤ Z_rad`, `c ≤ C_max`, `w ≤ W_rad`, and
     `Z_rad + C_max W_rad ≤ Z'_rad` give `z + c w ≤ Z'_rad`.
   - `bini_amortized_extraction_increment`: from
     `B (R_new + C_cat) ≤ B (R_old + wire_Z' + C_dum) + index_cost` and
     `wire_Z + C_dum ≤ C_cat + cat_err`, derive
     `B (R_new ∸ R_old) ≤ B (wire_Z' ∸ wire_Z) + B cat_err + index_cost`.

3. **Section 3 — Birth Increments of `H` and `J` & Order-Swap Read Bounds (§12.3, `t:birth`)**:
   - `independent_diagonal_zero_increment_error`: `inc_H = inc_J = W_S log_d` gives
     `|inc_H - inc_J| = 0`.
   - `stage_increment_interval_diff_le_err`: both `inc_H, inc_J ∈ [b, b + ε]` give
     `|inc_H - inc_J| ≤ ε`.
   - `two_stage_increment_errors_add`: errors `e₁, e₂` across two stages add to bound
     `|(H₁ + H₂) - (J₁ + J₂)| ≤ e₁ + e₂`.
   - `read_order_swap_increment_sandwich`: comparing two orderings reaching the same joint value
     gives `|read_after - read_before| ≤ ε`.

4. **Section 4 — Digit Carry Balance, Balanced Precision `τ = R^{-1/2}`, & Aperture Profile
   (§12.1–12.4, `a:digitprecision`, `a:F`, Definition `a:full`)**:
   - `three_share_digit_sum_balance`: `y_trunc = shares_before + q_step C_j` and
     `shares_at_j = u₁ + u₂ + u₃` yield the exact carry identity for `y_trunc + q_step o_j`.
   - `balanced_precision_loss_sum`: when `R = s²` (representing `τ = 1/s = R^{-1/2}`),
     the cleared carry + extrapolation cost satisfies `(c₁ s + c₂ s) s = (c₁ + c₂) R`.
   - `aperture_taper_profile_bounds`: for `F ≤ s` everywhere and `F = s` on `Ω`,
     `min(τ F, τ s) = τ F` everywhere and `min(τ F, τ s) = τ s` on `Ω`.
   - `full_digit_initial_HJ_accumulation`: accumulating two stages with
     `H_k + B_k ≤ J_k + err_k` yields `(H₁ + H₂) + (B₁ + B₂) ≤ (J₁ + J₂) + (err₁ + err₂)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.SensorExtractionAndDigitIncrement

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_le le_absd_l le_absd_r absd_symm absd_congr absd_triangle absd_scale_eq)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem le_meet_local {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] le c a) (hb : Γ ⊢[PRAAx] le c b) :
    Γ ⊢[PRAAx] le c (meet a b) :=
  .orE (le_total a b)
    (le_congr (.eqRefl c) (meet_left Prf.hyp0).eqSymm ha.wk)
    (le_congr (.eqRefl c) (meet_right Prf.hyp0).eqSymm hb.wk)

private theorem rem_eq_self_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] rem a b ≐ a := by
  have hb : Γ ⊢[PRAAx] le one b := le_trans (le_congr (.eqRefl one) (.eqRefl _) (Order.succ_le_succ (zero_le a))) h
  have huniq := div_mod_unique_at (Common.pos_of_one_le hb)
    (((congrAdd (mul_zero b) (.eqRefl a)).eqTrans (zero_add a)).eqSymm) h
  exact .andE₂ huniq

private theorem absd_le_of_in_interval {x y b eps : PTm n}
    (hx_lo : Γ ⊢[PRAAx] le b x) (hx_hi : Γ ⊢[PRAAx] le x (b + eps))
    (hy_lo : Γ ⊢[PRAAx] le b y) (hy_hi : Γ ⊢[PRAAx] le y (b + eps)) :
    Γ ⊢[PRAAx] le (absd x y) eps :=
  absd_le
    (le_trans hx_hi (add_le_add_right eps hy_lo))
    (le_trans hy_hi (add_le_add_right eps hx_lo))

-- ============================================================================
-- Section 1: Low/high sensor Frobenius scaling & box injectivity
-- ============================================================================

/-- Cleared-denominator Frobenius scaling identity (`main.tex` §11.1):
`(p * σ) * (l * s) = (l * σ) * (p * s)`. -/
theorem frobenius_scale_cross_identity (p sigma l s : PTm n) :
    Γ ⊢[PRAAx] (p * sigma) * (l * s) ≐ (l * sigma) * (p * s) := by
  ipra_ring

/-- Closeness transfer under Frobenius scaling (`main.tex` §11.1):
if `|l s - σ S_i| ≤ ρ`, then `|(p σ)(l s) - (p σ)(σ S_i)| ≤ (p σ) ρ`. -/
theorem frobenius_scale_closeness_transfer {p sigma l s S_i rho : PTm n}
    (hclose : Γ ⊢[PRAAx] le (absd (l * s) (sigma * S_i)) rho) :
    Γ ⊢[PRAAx] le (absd ((p * sigma) * (l * s)) ((p * sigma) * (sigma * S_i)))
                  ((p * sigma) * rho) :=
  le_congr (absd_scale_eq (p * sigma) (l * s) (sigma * S_i)).eqSymm (.eqRefl _)
    (mul_le_mul_left (p * sigma) hclose)

/-- Injectivity of reduction modulo an auxiliary split prime `ℓ` on the box `Z`
(`main.tex` §11.3): if `0 < diff_norm ≤ box_bound < ℓ`, then `rem diff_norm ℓ = diff_norm`
and `0 < rem diff_norm ℓ`. -/
theorem box_norm_injectivity_mod_prime {diff_norm box_bound ell : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero diff_norm)
    (hle : Γ ⊢[PRAAx] le diff_norm box_bound)
    (hell : Γ ⊢[PRAAx] lt box_bound ell) :
    Γ ⊢[PRAAx] rem diff_norm ell ≐ diff_norm ⋏ lt zero (rem diff_norm ell) := by
  have hlt : Γ ⊢[PRAAx] lt diff_norm ell := lt_of_le_of_lt hle hell
  have hrem : Γ ⊢[PRAAx] rem diff_norm ell ≐ diff_norm := rem_eq_self_of_lt hlt
  exact .andI hrem (lt_congr (.eqRefl zero) hrem.eqSymm hpos)

/-- Catalyst pressure lower bound from residue wire (`main.tex` §11.3, eq. `r:catalystlower`):
from `wire_val ≤ C_res + frob_err` and `C_res + C_dum ≤ C_geom`, we get
`wire_val ≤ (C_geom ∸ C_dum) + frob_err`. -/
theorem catalyst_pressure_lower_from_wire {wire_val C_res C_dum C_geom frob_err : PTm n}
    (hwire : Γ ⊢[PRAAx] le wire_val (C_res + frob_err))
    (hdom : Γ ⊢[PRAAx] le (C_res + C_dum) C_geom) :
    Γ ⊢[PRAAx] le wire_val (monus C_geom C_dum + frob_err) := by
  have hbase : Γ ⊢[PRAAx] le C_dum C_geom := le_trans (le_add_left C_dum C_res) hdom
  have hres : Γ ⊢[PRAAx] le C_res (monus C_geom C_dum) :=
    le_of_add_le_add_right (c := C_dum)
      (le_congr (.eqRefl _) ((eq_add_of_le hbase).eqTrans (add_comm _ _)) hdom)
  exact le_trans hwire (add_le_add_right frob_err hres)

-- ============================================================================
-- Section 2: Bini shared-index interpolation & three-clause catalyst read
-- ============================================================================

/-- Rearrangement identity for the three-clause catalyst read (`main.tex` §11.3,
`z' - c w = -c (w + Y) + c Y + z'`): if `z' = z + c w`, then
`z' + c Y = c (w + Y) + z`. -/
theorem catalyst_three_clause_linear_identity {z_prime z c w Y : PTm n}
    (hz : Γ ⊢[PRAAx] z_prime ≐ z + c * w) :
    Γ ⊢[PRAAx] z_prime + c * Y ≐ c * (w + Y) + z := by
  have h1 : Γ ⊢[PRAAx] z_prime + c * Y ≐ (z + c * w) + c * Y :=
    congrAdd hz (.eqRefl (c * Y))
  have h2 : Γ ⊢[PRAAx] (z + c * w) + c * Y ≐ c * (w + Y) + z := by ipra_ring
  exact h1.eqTrans h2

/-- Minimum lower bound for a three-clause mask read (`main.tex` §11.3). -/
theorem three_clause_read_min_lower {prof f_clause g_clause V_clause : PTm n}
    (hf : Γ ⊢[PRAAx] le prof f_clause)
    (hg : Γ ⊢[PRAAx] le prof g_clause)
    (hV : Γ ⊢[PRAAx] le prof V_clause) :
    Γ ⊢[PRAAx] le prof (meet (meet f_clause g_clause) V_clause) :=
  le_meet_local (le_meet_local hf hg) hV

/-- Translate containment in the enlarged box `Z'` (`main.tex` §11.3):
if `z ≤ Z_rad`, `c ≤ C_max`, `w ≤ W_rad`, and `Z_rad + C_max * W_rad ≤ Z'_rad`,
then `z + c * w ≤ Z'_rad`. -/
theorem enlarged_box_contains_translate {z c w Z_rad C_max W_rad Z_prime_rad : PTm n}
    (hz : Γ ⊢[PRAAx] le z Z_rad)
    (hc : Γ ⊢[PRAAx] le c C_max)
    (hw : Γ ⊢[PRAAx] le w W_rad)
    (hbox : Γ ⊢[PRAAx] le (Z_rad + C_max * W_rad) Z_prime_rad) :
    Γ ⊢[PRAAx] le (z + c * w) Z_prime_rad := by
  have hcw : Γ ⊢[PRAAx] le (c * w) (C_max * W_rad) :=
    le_trans (mul_le_mul_left c hw) (mul_le_mul_right W_rad hc)
  have hsum : Γ ⊢[PRAAx] le (z + c * w) (Z_rad + C_max * W_rad) :=
    le_trans (add_le_add_right (c * w) hz) (add_le_add_left Z_rad hcw)
  exact le_trans hsum hbox

/-- Bini shared-index amortized extraction bound (`main.tex` §11.3):
from `B (R_new + C_cat) ≤ B (R_old + wire_Z' + C_dum) + index_cost`,
`wire_Z + C_dum ≤ C_cat + cat_err`, and `wire_Z ≤ wire_Z'`, derive
`B (R_new ∸ R_old) ≤ B (wire_Z' ∸ wire_Z) + B cat_err + index_cost`. -/
theorem bini_amortized_extraction_increment
    {B R_new R_old C_cat C_dum wire_Z wire_Z' cat_err index_cost : PTm n}
    (hinterp : Γ ⊢[PRAAx]
      le (B * (R_new + C_cat)) (B * (R_old + wire_Z' + C_dum) + index_cost))
    (hcat : Γ ⊢[PRAAx] le (wire_Z + C_dum) (C_cat + cat_err))
    (hmono : Γ ⊢[PRAAx] le wire_Z wire_Z') :
    Γ ⊢[PRAAx]
      le (B * monus R_new R_old) (B * monus wire_Z' wire_Z + B * cat_err + index_cost) := by
  have hBcat : Γ ⊢[PRAAx] le (B * (wire_Z + C_dum)) (B * (C_cat + cat_err)) :=
    mul_le_mul_left B hcat
  have hstep1 : Γ ⊢[PRAAx]
      le (B * R_new + B * (wire_Z + C_dum)) (B * R_new + B * (C_cat + cat_err)) :=
    add_le_add_left (B * R_new) hBcat
  have hrearr1 : Γ ⊢[PRAAx]
      B * R_new + B * (C_cat + cat_err) ≐ B * (R_new + C_cat) + B * cat_err := by ipra_ring
  have hstep2 : Γ ⊢[PRAAx]
      le (B * (R_new + C_cat) + B * cat_err)
         ((B * (R_old + wire_Z' + C_dum) + index_cost) + B * cat_err) :=
    add_le_add_right (B * cat_err) hinterp
  have hchain : Γ ⊢[PRAAx]
      le (B * R_new + B * (wire_Z + C_dum))
         ((B * (R_old + wire_Z' + C_dum) + index_cost) + B * cat_err) :=
    le_trans (le_congr (.eqRefl _) hrearr1 hstep1) hstep2
  have hcancel_dum : Γ ⊢[PRAAx]
      le (B * R_new + B * wire_Z)
         (B * R_old + B * wire_Z' + B * cat_err + index_cost) := by
    have hl : Γ ⊢[PRAAx]
        B * R_new + B * (wire_Z + C_dum) ≐ (B * R_new + B * wire_Z) + B * C_dum := by
      ipra_ring
    have hr : Γ ⊢[PRAAx]
        (B * (R_old + wire_Z' + C_dum) + index_cost) + B * cat_err
          ≐ (B * R_old + B * wire_Z' + B * cat_err + index_cost) + B * C_dum := by
      ipra_ring
    exact le_of_add_le_add_right (c := B * C_dum) (le_congr hl hr hchain)
  refine .orE (le_total R_new R_old) ?_ ?_
  · have hz : (le R_new R_old :: Γ) ⊢[PRAAx] monus R_new R_old ≐ zero := Prf.hyp0
    have hl : (le R_new R_old :: Γ) ⊢[PRAAx] B * monus R_new R_old ≐ zero :=
      (congrMul (.eqRefl B) hz).eqTrans (mul_zero B)
    exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)
  · have hspR : (le R_old R_new :: Γ) ⊢[PRAAx]
        R_new ≐ R_old + monus R_new R_old := eq_add_of_le Prf.hyp0
    have hspW : (le R_old R_new :: Γ) ⊢[PRAAx]
        wire_Z' ≐ wire_Z + monus wire_Z' wire_Z := eq_add_of_le hmono.wk
    have hl : (le R_old R_new :: Γ) ⊢[PRAAx]
        B * R_new + B * wire_Z
          ≐ B * monus R_new R_old + (B * R_old + B * wire_Z) := by
      have h1 := congrAdd (congrMul (.eqRefl B) hspR) (.eqRefl (B * wire_Z))
      have h2 : (le R_old R_new :: Γ) ⊢[PRAAx]
          B * (R_old + monus R_new R_old) + B * wire_Z
            ≐ B * monus R_new R_old + (B * R_old + B * wire_Z) := by ipra_ring
      exact h1.eqTrans h2
    have hr : (le R_old R_new :: Γ) ⊢[PRAAx]
        B * R_old + B * wire_Z' + B * cat_err + index_cost
          ≐ (B * monus wire_Z' wire_Z + B * cat_err + index_cost) + (B * R_old + B * wire_Z) := by
      have h1 := congrAdd (congrAdd (congrAdd (.eqRefl (B * R_old))
        (congrMul (.eqRefl B) hspW)) (.eqRefl (B * cat_err))) (.eqRefl index_cost)
      have h2 : (le R_old R_new :: Γ) ⊢[PRAAx]
          B * R_old + B * (wire_Z + monus wire_Z' wire_Z) + B * cat_err + index_cost
            ≐ (B * monus wire_Z' wire_Z + B * cat_err + index_cost) + (B * R_old + B * wire_Z) := by
        ipra_ring
      exact h1.eqTrans h2
    exact le_of_add_le_add_right (c := B * R_old + B * wire_Z)
      (le_congr hl hr hcancel_dum.wk)

-- ============================================================================
-- Section 3: Birth increments of H and J & order-swap read bounds
-- ============================================================================

/-- An independent diagonal on `S` contributes zero increment error (`main.tex` §12.3). -/
theorem independent_diagonal_zero_increment_error {inc_H inc_J W_S log_d : PTm n}
    (hH : Γ ⊢[PRAAx] inc_H ≐ W_S * log_d)
    (hJ : Γ ⊢[PRAAx] inc_J ≐ W_S * log_d) :
    Γ ⊢[PRAAx] absd inc_H inc_J ≐ zero := by
  have hle : Γ ⊢[PRAAx] le (absd inc_H inc_J) zero :=
    absd_le_of_in_interval
      (le_congr (.eqRefl _) hH.eqSymm (le_refl _))
      (le_congr hH.eqSymm (add_zero _).eqSymm (le_refl _))
      (le_congr (.eqRefl _) hJ.eqSymm (le_refl _))
      (le_congr hJ.eqSymm (add_zero _).eqSymm (le_refl _))
  exact le_antisymm hle (zero_le _)

/-- A stage with both increments in `[b, b + ε]` has increment error at most `ε`
(`main.tex` §12.3). -/
theorem stage_increment_interval_diff_le_err {inc_H inc_J b eps : PTm n}
    (hH_lo : Γ ⊢[PRAAx] le b inc_H) (hH_hi : Γ ⊢[PRAAx] le inc_H (b + eps))
    (hJ_lo : Γ ⊢[PRAAx] le b inc_J) (hJ_hi : Γ ⊢[PRAAx] le inc_J (b + eps)) :
    Γ ⊢[PRAAx] le (absd inc_H inc_J) eps :=
  absd_le_of_in_interval hH_lo hH_hi hJ_lo hJ_hi

/-- Increment errors add across consecutive stages (`main.tex` §12.3). -/
theorem two_stage_increment_errors_add {H1 H2 J1 J2 b1 b2 e1 e2 : PTm n}
    (hH1_lo : Γ ⊢[PRAAx] le b1 H1) (hH1_hi : Γ ⊢[PRAAx] le H1 (b1 + e1))
    (hJ1_lo : Γ ⊢[PRAAx] le b1 J1) (hJ1_hi : Γ ⊢[PRAAx] le J1 (b1 + e1))
    (hH2_lo : Γ ⊢[PRAAx] le b2 H2) (hH2_hi : Γ ⊢[PRAAx] le H2 (b2 + e2))
    (hJ2_lo : Γ ⊢[PRAAx] le b2 J2) (hJ2_hi : Γ ⊢[PRAAx] le J2 (b2 + e2)) :
    Γ ⊢[PRAAx] le (absd (H1 + H2) (J1 + J2)) (e1 + e2) := by
  have hloH : Γ ⊢[PRAAx] le (b1 + b2) (H1 + H2) :=
    le_trans (add_le_add_right b2 hH1_lo) (add_le_add_left H1 hH2_lo)
  have hloJ : Γ ⊢[PRAAx] le (b1 + b2) (J1 + J2) :=
    le_trans (add_le_add_right b2 hJ1_lo) (add_le_add_left J1 hJ2_lo)
  have hrearr : Γ ⊢[PRAAx] (b1 + e1) + (b2 + e2) ≐ (b1 + b2) + (e1 + e2) := by ipra_ring
  have hhiH : Γ ⊢[PRAAx] le (H1 + H2) ((b1 + b2) + (e1 + e2)) :=
    le_congr (.eqRefl _) hrearr
      (le_trans (add_le_add_right H2 hH1_hi) (add_le_add_left (b1 + e1) hH2_hi))
  have hhiJ : Γ ⊢[PRAAx] le (J1 + J2) ((b1 + b2) + (e1 + e2)) :=
    le_congr (.eqRefl _) hrearr
      (le_trans (add_le_add_right J2 hJ1_hi) (add_le_add_left (b1 + e1) hJ2_hi))
  exact absd_le_of_in_interval hloH hhiH hloJ hhiJ

/-- Order-swap increment sandwich (`main.tex` §12.3): when adding a step before or after
a read produces the same joint value and both step increments lie in `[b, b + ε]`, the two
read increments differ by at most `ε`. -/
theorem read_order_swap_increment_sandwich
    {J_base step_before step_after read_before read_after b eps : PTm n}
    (hsame : Γ ⊢[PRAAx]
      J_base + step_before + read_after ≐ J_base + read_before + step_after)
    (hb1 : Γ ⊢[PRAAx] le b step_before) (hb2 : Γ ⊢[PRAAx] le step_before (b + eps))
    (ha1 : Γ ⊢[PRAAx] le b step_after) (ha2 : Γ ⊢[PRAAx] le step_after (b + eps)) :
    Γ ⊢[PRAAx] le (absd read_after read_before) eps := by
  have heq : Γ ⊢[PRAAx] step_before + read_after ≐ read_before + step_after := by
    have hl : Γ ⊢[PRAAx]
        (step_before + read_after) + J_base ≐ J_base + step_before + read_after := by ipra_ring
    have hr : Γ ⊢[PRAAx]
        J_base + read_before + step_after ≐ (read_before + step_after) + J_base := by ipra_ring
    have hsum : Γ ⊢[PRAAx]
        (step_before + read_after) + J_base ≐ (read_before + step_after) + J_base :=
      hl.eqTrans (hsame.eqTrans hr)
    exact le_antisymm
      (le_of_add_le_add_right (c := J_base) (le_congr hsum.eqSymm (.eqRefl _) (le_refl _)))
      (le_of_add_le_add_right (c := J_base) (le_congr hsum (.eqRefl _) (le_refl _)))
  have h1 : Γ ⊢[PRAAx] le read_after (read_before + eps) := by
    have hs : Γ ⊢[PRAAx] le (b + read_after) (read_before + (b + eps)) :=
      le_trans (add_le_add_right read_after hb1)
        (le_trans (le_congr heq.eqSymm (.eqRefl _) (le_refl _))
          (add_le_add_left read_before ha2))
    have hr : Γ ⊢[PRAAx] read_before + (b + eps) ≐ (read_before + eps) + b := by ipra_ring
    exact le_of_add_le_add_right (c := b)
      (le_congr (add_comm b read_after) hr hs)
  have h2 : Γ ⊢[PRAAx] le read_before (read_after + eps) := by
    have hs : Γ ⊢[PRAAx] le (b + read_before) (read_after + (b + eps)) :=
      le_trans (add_le_add_right read_before ha1)
        (le_trans (le_congr (add_comm read_before step_after) (.eqRefl _)
          (le_congr heq (.eqRefl _) (le_refl _)))
          (le_congr (add_comm read_after step_before) (.eqRefl _)
            (add_le_add_left read_after hb2)))
    have hr : Γ ⊢[PRAAx] read_after + (b + eps) ≐ (read_after + eps) + b := by ipra_ring
    exact le_of_add_le_add_right (c := b)
      (le_congr (add_comm b read_before) hr hs)
  exact absd_le h1 h2

-- ============================================================================
-- Section 4: Digit carry balance, balanced precision, and aperture profile
-- ============================================================================

/-- Exact three-share carry balance (`main.tex` §12.1): if
`y_trunc = shares_before + q_step * C_j` and `shares_at_j = u₁ + u₂ + u₃`, then
`y_trunc = shares_before + q_step * (u₁ + u₂ + u₃) + q_step * o_j` whenever
`C_j = shares_at_j + o_j`. -/
theorem three_share_digit_sum_balance
    {y_trunc shares_before q_step C_j shares_at_j u1 u2 u3 o_j : PTm n}
    (hy : Γ ⊢[PRAAx] y_trunc ≐ shares_before + q_step * C_j)
    (hs : Γ ⊢[PRAAx] shares_at_j ≐ u1 + u2 + u3)
    (hC : Γ ⊢[PRAAx] C_j ≐ shares_at_j + o_j) :
    Γ ⊢[PRAAx]
      y_trunc ≐ shares_before + q_step * (u1 + u2 + u3) + q_step * o_j := by
  have h1 : Γ ⊢[PRAAx] C_j ≐ (u1 + u2 + u3) + o_j :=
    hC.eqTrans (congrAdd hs (.eqRefl o_j))
  have h2 : Γ ⊢[PRAAx]
      y_trunc ≐ shares_before + q_step * ((u1 + u2 + u3) + o_j) :=
    hy.eqTrans (congrAdd (.eqRefl shares_before) (congrMul (.eqRefl q_step) h1))
  have h3 : Γ ⊢[PRAAx]
      shares_before + q_step * ((u1 + u2 + u3) + o_j)
        ≐ shares_before + q_step * (u1 + u2 + u3) + q_step * o_j := by ipra_ring
  exact h2.eqTrans h3

/-- Balancing carry loss `c₁ / s` and extrapolation loss `c₂ s / R` at `R = s²`
(i.e. `τ = 1/s = R^{-1/2}`, `main.tex` §12.2, eq. `a:digitprecision`). -/
theorem balanced_precision_loss_sum {R s c1 c2 : PTm n}
    (hR : Γ ⊢[PRAAx] R ≐ s * s) :
    Γ ⊢[PRAAx] (c1 * s + c2 * s) * s ≐ (c1 + c2) * R := by
  have h1 : Γ ⊢[PRAAx] (c1 * s + c2 * s) * s ≐ (c1 + c2) * (s * s) := by ipra_ring
  exact h1.eqTrans (congrMul (.eqRefl (c1 + c2)) hR.eqSymm)

/-- Aperture read profile bounds (`main.tex` §12.2, eq. `a:F`):
if `F ≤ s` everywhere and `F = s` on the aperture `Ω`, then `min(τ F, τ s) = τ F`
everywhere and `min(τ F, τ s) = τ s` on `Ω`. -/
theorem aperture_taper_profile_bounds {tau F s : PTm n}
    (hle : Γ ⊢[PRAAx] le F s)
    (heq : Γ ⊢[PRAAx] F ≐ s) :
    Γ ⊢[PRAAx] meet (tau * F) (tau * s) ≐ tau * F ⋏
               meet (tau * F) (tau * s) ≐ tau * s :=
  let hmin := meet_left (mul_le_mul_left tau hle)
  .andI hmin (hmin.eqTrans (congrMul (.eqRefl tau) heq))

/-- Accumulating the initial `H`–`J` allowance bound across two stages
(`main.tex` §12.4, Definition `a:full`). -/
theorem full_digit_initial_HJ_accumulation {H1 H2 B1 B2 J1 J2 err1 err2 : PTm n}
    (h1 : Γ ⊢[PRAAx] le (H1 + B1) (J1 + err1))
    (h2 : Γ ⊢[PRAAx] le (H2 + B2) (J2 + err2)) :
    Γ ⊢[PRAAx] le ((H1 + H2) + (B1 + B2)) ((J1 + J2) + (err1 + err2)) := by
  have hsum : Γ ⊢[PRAAx] le ((H1 + B1) + (H2 + B2)) ((J1 + err1) + (J2 + err2)) :=
    le_trans (add_le_add_right (H2 + B2) h1) (add_le_add_left (J1 + err1) h2)
  have hl : Γ ⊢[PRAAx] (H1 + H2) + (B1 + B2) ≐ (H1 + B1) + (H2 + B2) := by ipra_ring
  have hr : Γ ⊢[PRAAx] (J1 + err1) + (J2 + err2) ≐ (J1 + J2) + (err1 + err2) := by ipra_ring
  exact le_congr hl.eqSymm hr hsum

end LeanProofs.IPRA.Algebra.FiniteAlgebra.SensorExtractionAndDigitIncrement
