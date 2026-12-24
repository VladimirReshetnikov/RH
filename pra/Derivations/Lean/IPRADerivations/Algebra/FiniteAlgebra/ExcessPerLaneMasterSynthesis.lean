import IPRADerivations.Algebra.FiniteAlgebra.FilteredPowerGatesAndRetention
import IPRADerivations.Algebra.FiniteAlgebra.FilteredPowerProbeDepthAndTangentLocalization
import IPRADerivations.Algebra.FiniteAlgebra.ControlledPermutationReflectionAndTwist
import IPRADerivations.Algebra.FiniteAlgebra.SensorExtractionAndDigitIncrement
import IPRADerivations.Algebra.FiniteAlgebra.SymmetricAlgebraPressureAndTagProbes
import IPRADerivations.Algebra.FiniteAlgebra.FiniteValueReadsAndKnowledgeRules
import IPRADerivations.Algebra.FiniteAlgebra.PlacedTensorAdelicComparisonAndExcess
import IPRADerivations.Algebra.FiniteAlgebra.SpectralCutsAndTransferAlgebra

/-!
# End-to-End Excess-per-Lane Master Synthesis (OpenAI ERH Architecture in iPRA)

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) synthesis module outside `GRH/` (zero `GRH/` file imports)
chaining all components of the OpenAI ERH proof architecture (Sections 4–20 and Appendix A)
across Waves 12–20:

1. **Arithmetic Upper-Bound Pipeline (`Theorem r:bound`)**:
   - `arithmetic_probe_to_catalyst_chain`: combines probe-increment telescoping (`§8`),
     completion bounds (`§8`), tag-marker score restoration (`§9`), and catalyst lower bounds
     (`§11`) into a single residue-wire pressure inequality.
   - `arithmetic_bini_to_excess_upper`: chains Bini amortized extraction (`§11.3`),
     order-swap read stability (`§12.3`), and adelic finite-place reduction (`§4.3`) to bound
     `J(T^+) ∸ (H(T) + B_low)` per lane.
   - `spectral_cut_transfer_to_tag_margin`: chains cut-mask excess bounds, triangle density
     (`§10.2`), and product-rule tag failure (`§10.4`) with phase-test margin addition (`§9.2`).
   - `arithmetic_upper_bound_assembled`: combines finite-value reveal bounds (`§6.1`),
     baseline conservation (`§6.2`), and the excess-per-lane upper bound.

2. **Geometric Construction Lower-Bound Pipeline (`Theorem r:construction`)**:
   - `geometric_mirror_and_twist_chain`: combines CAT(0) squared-distance capacity (`§14.2`),
     mirror cross-submodularity (`§14.4`), and active-strip integrand identity (`§14.4`) with
     twist superadditivity (`§14.3`).
   - `geometric_filtered_power_cone_chain`: combines two-products gate identity (`§15`),
     tangent-window confinement (`§16.3.2`), filtered multiplication weight tolerance (`§16.3.3`),
     and joint cone coordinate lowering (`§16.2`).
   - `geometric_digit_birth_and_aperture_chain`: combines balanced `τ = R^{-1/2}` loss (`§12.2`),
     aperture profile bounds (`§12.2`), three-share carry balance (`§12.1`), and two-stage
     `H`/`J` increment error accumulation (`§12.3`).
   - `geometric_lower_bound_assembled`: assembles the per-lane construction lower bound
     `gain_A * n ≤ (J(T^+) ∸ (H(T) + B_low)) + err_geom * n`.

3. **Master Contradiction & Unified Synthesis**:
   - `excess_pipeline_scale_and_variance`: combines the exponent budget `2 + 12 ξ ≤ 2 + 50 ξ < 2 + 60 ξ`
     with the quadratic chord gap (`§16.3.1`) and tilt-loss cap (`§16.3.1`).
   - `diagonal_read_and_knowledge_closure`: combines independent diagonal exactness (`§6.2`),
     order-swap freeness (`§6.4`), and ideal quotient invariance (`§10.2`).
   - `master_erh_contradiction`: derives `Fm.bot` directly from the assembled arithmetic upper
     bound (`Theorem r:bound`) and geometric construction lower bound (`Theorem r:construction`)
     whenever `err_arith + err_geom < gain_A` and `n_lanes ≥ 1`.
   - `master_erh_target_of_excess_gap`: derives any target formula `φ` (in particular
     `RiemannIPRA.RH` once the analytic/geometric instantiations are supplied) from the unified
     arithmetic-vs-geometric excess pipeline.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.ExcessPerLaneMasterSynthesis

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance (absd)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement (join)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerGatesAndRetention
  (two_products_add_identity)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.FilteredPowerProbeDepthAndTangentLocalization
  (read_truncation_monus_eq_meet joint_cone_coordinate_lower shallow_star_confines_to_window
   filtered_mul_weight_within_tolerance quadratic_chord_gap_lower tilt_loss_region_cap)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.ControlledPermutationReflectionAndTwist
  (cat0_squared_distance_lower twist_superadditive mirror_cross_submodularity_lower
   mirror_integrand_strip_identity)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.SensorExtractionAndDigitIncrement
  (catalyst_pressure_lower_from_wire bini_amortized_extraction_increment
   two_stage_increment_errors_add balanced_precision_loss_sum aperture_taper_profile_bounds
   full_digit_initial_HJ_accumulation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.SymmetricAlgebraPressureAndTagProbes
  (probe_increment_bound_telescoping probe_completion_destination_bound
   tag_marker_lowered_score_restore tag_phase_test_margin_sum)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.FiniteValueReadsAndKnowledgeRules
  (reveal_label_upper_bound read_baseline_identity diagonal_read_exact_increment
   knowledge_order_swap_free)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.PlacedTensorAdelicComparisonAndExcess
  (adelic_finite_place_reduction_bound excess_le_final_minus_low
   main_theorem_scale_budget main_theorem_excess_contradiction
   main_theorem_rh_from_excess_bounds)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.SpectralCutsAndTransferAlgebra
  (cut_support_lower_bounds_abs_x cut_triangle_area_density_bound
   tagAdd product_failure_pigeonhole failure_set_ideal_quotient_invariance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Arithmetic Upper-Bound Pipeline (Theorem r:bound)
-- ============================================================================

/-- Chains probe-increment telescoping (§8), completion bound (§8), tag-marker
score restoration (§9), and catalyst pressure lower bound (§11). -/
theorem arithmetic_probe_to_catalyst_chain
    {C0 C1 C2 I1 I2 J_mid J J' G1 G2 R_plus R_base R_minus k_beta err
     wire_val C_res C_dum C_geom frob_err : PTm n}
    (hp1 : Γ ⊢[PRAAx] le C1 (C0 + I1))
    (hp2 : Γ ⊢[PRAAx] le C2 (C1 + I2))
    (hcomp : Γ ⊢[PRAAx] le J' (J_mid + (G1 + G2)))
    (hprobe : Γ ⊢[PRAAx] le J_mid (J + C2))
    (hdrop : Γ ⊢[PRAAx] le (R_plus + k_beta) R_base)
    (hcmp : Γ ⊢[PRAAx] le R_base (R_minus + k_beta + err))
    (hwire : Γ ⊢[PRAAx] le wire_val (C_res + frob_err))
    (hdom : Γ ⊢[PRAAx] le (C_res + C_dum) C_geom) :
    Γ ⊢[PRAAx]
      le C2 (C0 + (I1 + I2)) ⋏
      le J' ((J + C2) + (G1 + G2)) ⋏
      le R_plus (R_minus + err) ⋏
      le wire_val (monus C_geom C_dum + frob_err) :=
  .andI (probe_increment_bound_telescoping hp1 hp2)
    (.andI (probe_completion_destination_bound hcomp hprobe)
      (.andI (tag_marker_lowered_score_restore hdrop hcmp)
        (catalyst_pressure_lower_from_wire hwire hdom)))

/-- Chains Bini amortized extraction (§11.3) with adelic finite-place reduction (§4.3)
and excess-per-output comparison (§5.1). -/
theorem arithmetic_bini_to_excess_upper
    {B R_new R_old C_cat C_dum wire_Z wire_Z' cat_err index_cost
     J_plus J_low J_T H_T B_low : PTm n}
    (hinterp : Γ ⊢[PRAAx]
      le (B * (R_new + C_cat)) (B * (R_old + wire_Z' + C_dum) + index_cost))
    (hcat : Γ ⊢[PRAAx] le (wire_Z + C_dum) (C_cat + cat_err))
    (hmono : Γ ⊢[PRAAx] le wire_Z wire_Z')
    (hred : Γ ⊢[PRAAx] le J_T H_T)
    (hrev : Γ ⊢[PRAAx] le J_low (J_T + B_low)) :
    Γ ⊢[PRAAx]
      le (B * monus R_new R_old) (B * monus wire_Z' wire_Z + B * cat_err + index_cost) ⋏
      le J_low (H_T + B_low) ⋏
      le (monus J_plus (H_T + B_low)) (monus J_plus J_low) :=
  .andI (bini_amortized_extraction_increment hinterp hcat hmono)
    (.andI (adelic_finite_place_reduction_bound hred hrev)
      (excess_le_final_minus_low hred hrev))

/-- Chains spectral-cut triangle density (§10.2), product-rule tag failure (§10.4),
and strict phase-test margin addition (§9.2). -/
theorem spectral_cut_transfer_to_tag_margin
    {u_x b d_abs M C density_num m_cap tau_x tau_y r
     a_tag b_tag beta L1 G1 L2 G2 : PTm n}
    (hMpos : Γ ⊢[PRAAx] le one M)
    (hsupp : Γ ⊢[PRAAx] le (absd u_x b) d_abs)
    (hMd : Γ ⊢[PRAAx] le (M * d_abs) C)
    (hM : Γ ⊢[PRAAx] le (num 2 * C) (M * b))
    (hdens : Γ ⊢[PRAAx] le (density_num * (u_x * u_x)) C)
    (hfail : Γ ⊢[PRAAx] lt (tagAdd m_cap tau_x tau_y) r)
    (hr : Γ ⊢[PRAAx] le r m_cap)
    (ht1 : Γ ⊢[PRAAx] lt (a_tag * beta) (L1 + G1))
    (ht2 : Γ ⊢[PRAAx] lt (b_tag * beta) (L2 + G2)) :
    Γ ⊢[PRAAx]
      le (density_num * (b * b)) (num 4 * C) ⋏
      lt (tau_x + tau_y) r ⋏
      lt ((a_tag + b_tag) * beta) ((L1 + L2) + (G1 + G2)) :=
  .andI
    (cut_triangle_area_density_bound hdens
      (cut_support_lower_bounds_abs_x hMpos hsupp hMd hM))
    (.andI (product_failure_pigeonhole hfail hr)
      (tag_phase_test_margin_sum ht1 ht2))

/-- Assembles the arithmetic upper bound from reveal (§6.1), baseline conservation (§6.2),
and the per-lane excess cap. -/
theorem arithmetic_upper_bound_assembled
    {J_T J_T' W_S W_R log_d sum_h f log_G J_plus H_T B_low err_arith n_lanes : PTm n}
    (hrev : Γ ⊢[PRAAx] le J_T' (J_T + monus W_R W_S * log_d))
    (hf : Γ ⊢[PRAAx] le f sum_h)
    (hup : Γ ⊢[PRAAx] le (monus J_plus (H_T + B_low)) (err_arith * n_lanes)) :
    Γ ⊢[PRAAx]
      le (monus J_T' J_T) (monus W_R W_S * log_d) ⋏
      (monus sum_h f * log_G + f * log_G ≐ sum_h * log_G) ⋏
      le (monus J_plus (H_T + B_low)) (err_arith * n_lanes) :=
  .andI (reveal_label_upper_bound hrev)
    (.andI (read_baseline_identity hf) hup)

-- ============================================================================
-- Section 2: Geometric Construction Lower-Bound Pipeline (Theorem r:construction)
-- ============================================================================

/-- Chains CAT(0) squared-distance capacity (§14.2), twist superadditivity (§14.3),
mirror cross-submodularity (§14.4), and active-strip integrand identity (§14.4). -/
theorem geometric_mirror_and_twist_chain
    {t_num t_den rhoO rhoA rhoM J_k J_l J_kl W_S log_k log_l log_kl
     W_V_K1 W_D_K1 W_D_K1V W_D_K0V T s r_neg : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero t_num)
    (ht : Γ ⊢[PRAAx] le t_num t_den)
    (hmono : Γ ⊢[PRAAx] le rhoO rhoM)
    (hcat : Γ ⊢[PRAAx]
      le (t_den * t_den * (rhoM * rhoM) + t_num * monus t_den t_num)
         (t_den * monus t_den t_num * (rhoO * rhoO) + t_num * t_den * (rhoA * rhoA)))
    (hbk : Γ ⊢[PRAAx] le (W_S * log_k) J_k)
    (hbl : Γ ⊢[PRAAx] le (W_S * log_l) J_l)
    (hcmp : Γ ⊢[PRAAx] le (J_k + J_l + W_S * log_kl) (J_kl + W_S * (log_k + log_l)))
    (hsub : Γ ⊢[PRAAx] le W_D_K1 (W_D_K1V + W_V_K1))
    (hmir : Γ ⊢[PRAAx] le W_D_K1V W_D_K0V)
    (hT : Γ ⊢[PRAAx] le one T)
    (hhi : Γ ⊢[PRAAx] le r_neg (T * s)) :
    Γ ⊢[PRAAx]
      le (t_den * (rhoO * rhoO) + monus t_den t_num) (t_den * (rhoA * rhoA)) ⋏
      le (monus J_k (W_S * log_k) + monus J_l (W_S * log_l))
         (monus J_kl (W_S * log_kl)) ⋏
      le (monus W_D_K1 W_D_K0V) W_V_K1 ⋏
      (monus (monus T one * s) (monus (monus T one * s) (monus r_neg s))
        ≐ monus r_neg s) :=
  .andI (cat0_squared_distance_lower hpos ht hmono hcat)
    (.andI (twist_superadditive hbk hbl hcmp)
      (.andI (mirror_cross_submodularity_lower hsub hmir)
        (mirror_integrand_strip_identity hT hhi)))

/-- Chains the two-products gate identity (§15), tangent-window confinement (§16.3.2),
filtered multiplication weight tolerance (§16.3.3), and joint cone lowering (§16.2). -/
theorem geometric_filtered_power_cone_chain
    {b u a v branch1 f_star f_z ell zeta gap dist w0 i' t_x t_y s
     lam_s f_a target_base common_inc err joint_inc joint_diff
     sum_meet sum_excess sum_lam_s : PTm n}
    (hb : Γ ⊢[PRAAx] b ≐ u + a)
    (hbr : Γ ⊢[PRAAx] branch1 ≐ b * v)
    (hsh : Γ ⊢[PRAAx] lt f_star (ell + zeta))
    (hdom : Γ ⊢[PRAAx] le f_z f_star)
    (hchord : Γ ⊢[PRAAx] le w0 dist ⟶ le (ell + gap) f_z)
    (hgap : Γ ⊢[PRAAx] le zeta gap)
    (hdist : Γ ⊢[PRAAx] le (absd t_x t_y) (num 2 * w0))
    (hs : Γ ⊢[PRAAx] le (succ i') s)
    (hbase : Γ ⊢[PRAAx] le target_base (common_inc + err))
    (hstep : Γ ⊢[PRAAx] le common_inc (joint_inc + joint_diff))
    (hdiff : Γ ⊢[PRAAx] le joint_diff sum_excess)
    (hsplit : Γ ⊢[PRAAx] sum_meet + sum_excess ≐ sum_lam_s) :
    Γ ⊢[PRAAx]
      (u * v + a * v ≐ branch1) ⋏
      lt dist w0 ⋏
      le (num 2 * absd (succ i' * t_x) (t_x + i' * t_y)) (succ i' * s * w0) ⋏
      (monus lam_s (monus lam_s f_a) ≐ meet lam_s f_a) ⋏
      le (target_base + sum_meet) (joint_inc + sum_lam_s + err) :=
  .andI (two_products_add_identity hb hbr)
    (.andI (shallow_star_confines_to_window hsh hdom hchord hgap)
      (.andI (filtered_mul_weight_within_tolerance hdist hs)
        (.andI (read_truncation_monus_eq_meet lam_s f_a)
          (joint_cone_coordinate_lower hbase hstep hdiff hsplit))))

/-- Chains balanced precision `τ = R^{-1/2}` (§12.2), aperture profile bounds (§12.2),
two-stage `H`/`J` birth error accumulation (§12.3), and initial allowance accumulation (§12.4). -/
theorem geometric_digit_birth_and_aperture_chain
    {R s_rec c1 c2 tau F s H1 H2 J1 J2 b1 b2 e1 e2 B1 B2 err1 err2 : PTm n}
    (hR : Γ ⊢[PRAAx] R ≐ s_rec * s_rec)
    (hleF : Γ ⊢[PRAAx] le F s)
    (heqF : Γ ⊢[PRAAx] F ≐ s)
    (hH1_lo : Γ ⊢[PRAAx] le b1 H1) (hH1_hi : Γ ⊢[PRAAx] le H1 (b1 + e1))
    (hJ1_lo : Γ ⊢[PRAAx] le b1 J1) (hJ1_hi : Γ ⊢[PRAAx] le J1 (b1 + e1))
    (hH2_lo : Γ ⊢[PRAAx] le b2 H2) (hH2_hi : Γ ⊢[PRAAx] le H2 (b2 + e2))
    (hJ2_lo : Γ ⊢[PRAAx] le b2 J2) (hJ2_hi : Γ ⊢[PRAAx] le J2 (b2 + e2))
    (ha1 : Γ ⊢[PRAAx] le (H1 + B1) (J1 + err1))
    (ha2 : Γ ⊢[PRAAx] le (H2 + B2) (J2 + err2)) :
    Γ ⊢[PRAAx]
      ((c1 * s_rec + c2 * s_rec) * s_rec ≐ (c1 + c2) * R) ⋏
      (meet (tau * F) (tau * s) ≐ tau * F ⋏ meet (tau * F) (tau * s) ≐ tau * s) ⋏
      le (absd (H1 + H2) (J1 + J2)) (e1 + e2) ⋏
      le ((H1 + H2) + (B1 + B2)) ((J1 + J2) + (err1 + err2)) :=
  .andI (balanced_precision_loss_sum hR)
    (.andI (aperture_taper_profile_bounds hleF heqF)
      (.andI
        (two_stage_increment_errors_add
          hH1_lo hH1_hi hJ1_lo hJ1_hi hH2_lo hH2_hi hJ2_lo hJ2_hi)
        (full_digit_initial_HJ_accumulation ha1 ha2)))

/-- Assembles the geometric lower bound by combining initial `H`/`J` allowance with the
extra-digit residue gain per lane (`gain_A * n_lanes ≤ e_num + err_geom * n_lanes`). -/
theorem geometric_lower_bound_assembled
    {gain_A n_lanes J_plus H_T B_low err_geom delta_init delta_read : PTm n}
    (hinit : Γ ⊢[PRAAx] le (H_T + B_low) (J_plus + delta_init))
    (hgain : Γ ⊢[PRAAx] le (gain_A * n_lanes) (monus J_plus (H_T + B_low) + delta_read))
    (herr : Γ ⊢[PRAAx] le delta_read (err_geom * n_lanes)) :
    Γ ⊢[PRAAx]
      le (H_T + B_low) (J_plus + delta_init) ⋏
      le (gain_A * n_lanes) (monus J_plus (H_T + B_low) + err_geom * n_lanes) :=
  .andI hinit (le_trans hgain (add_le_add_left (monus J_plus (H_T + B_low)) herr))

-- ============================================================================
-- Section 3: Master Contradiction & Unified Synthesis
-- ============================================================================

/-- Combines the global exponent budget (`§5.4`) with the quadratic chord gap (`§16.3.1`)
and downward tilt-loss cap (`§16.3.1`). -/
theorem excess_pipeline_scale_and_variance
    {xi t t0 a0 b0 w0 delta m eta kappa T0 q k s r : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero xi)
    (hfar : Γ ⊢[PRAAx] le w0 (absd t t0))
    (ha : Γ ⊢[PRAAx] le (absd t0 a0) delta)
    (hb : Γ ⊢[PRAAx] le (absd t0 b0) delta)
    (hgap : Γ ⊢[PRAAx] le (delta + m) w0)
    (hs : Γ ⊢[PRAAx] le s (q * k))
    (hr : Γ ⊢[PRAAx] le r (T0 * s)) :
    Γ ⊢[PRAAx]
      (le (num 2 + num 12 * xi) (num 2 + num 50 * xi) ⋏
        lt (num 2 + num 50 * xi) (num 2 + num 60 * xi)) ⋏
      le (eta * (m * m)) (eta * (absd t a0 * absd t b0)) ⋏
      le (kappa * (num 2 * T0 * s + r)) (num 3 * kappa * T0 * q * k) :=
  .andI (main_theorem_scale_budget hpos)
    (.andI (quadratic_chord_gap_lower hfar ha hb hgap)
      (tilt_loss_region_cap hs hr))

/-- Combines independent diagonal exactness (`§6.2`), knowledge order-swap freeness (`§6.4`),
and failure-set ideal quotient invariance (`§10.2`). -/
theorem diagonal_read_and_knowledge_closure
    {f h_U J0 J_I J_C J_IC L_x L_y G : PTm n}
    (hI : Γ ⊢[PRAAx] J_I ≐ J0)
    (hIC : Γ ⊢[PRAAx] J_IC ≐ J_I)
    (hlo : Γ ⊢[PRAAx] le J0 J_C)
    (hhi : Γ ⊢[PRAAx] le J_C J_IC)
    (hy : Γ ⊢[PRAAx] lt G L_y) :
    Γ ⊢[PRAAx]
      (monus f (meet f h_U) ≐ monus f h_U) ⋏
      (J_C ≐ J0 ⋏ monus J_C J0 ≐ zero) ⋏
      ((le L_x G ⟶ le (meet L_x L_y) G) ⋏ (lt G L_x ⟶ lt G (meet L_x L_y))) :=
  .andI (diagonal_read_exact_increment f h_U)
    (.andI (knowledge_order_swap_free hI hIC hlo hhi)
      (failure_set_ideal_quotient_invariance hy))

/-- Master ERH contradiction (`main.tex` §5.4): combining the arithmetic upper bound
(`Theorem r:bound`) and the geometric construction lower bound (`Theorem r:construction`)
on `n_lanes ≥ 1` with `err_arith + err_geom < gain_A` derives `Fm.bot`. -/
theorem master_erh_contradiction
    {n_lanes J_plus H_T B_low err_arith err_geom gain_A : PTm n}
    (hn : Γ ⊢[PRAAx] le one n_lanes)
    (hup : Γ ⊢[PRAAx] le (monus J_plus (H_T + B_low)) (err_arith * n_lanes))
    (hlo : Γ ⊢[PRAAx]
      le (gain_A * n_lanes) (monus J_plus (H_T + B_low) + err_geom * n_lanes))
    (hgap : Γ ⊢[PRAAx] lt (err_arith + err_geom) gain_A) :
    Γ ⊢[PRAAx] Fm.bot :=
  main_theorem_excess_contradiction hn hup hlo hgap

/-- Derive any target formula `φ` (e.g., `RiemannIPRA.RH`) from the unified
arithmetic-vs-geometric excess pipeline. -/
theorem master_erh_target_of_excess_gap
    {n_lanes J_plus H_T B_low err_arith err_geom gain_A : PTm n}
    (φ : Fm PTm n)
    (hn : Γ ⊢[PRAAx] le one n_lanes)
    (hup : Γ ⊢[PRAAx] le (monus J_plus (H_T + B_low)) (err_arith * n_lanes))
    (hlo : Γ ⊢[PRAAx]
      le (gain_A * n_lanes) (monus J_plus (H_T + B_low) + err_geom * n_lanes))
    (hgap : Γ ⊢[PRAAx] lt (err_arith + err_geom) gain_A) :
    Γ ⊢[PRAAx] φ :=
  main_theorem_rh_from_excess_bounds φ hn hup hlo hgap

end LeanProofs.IPRA.Algebra.FiniteAlgebra.ExcessPerLaneMasterSynthesis
