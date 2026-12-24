import IPRADerivations.Algebra.FiniteAlgebra.ExcessPerLaneMasterSynthesis

/-!
# Finitary Common-Scale Schedule and Effective Cut Selection in iPRA

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports)
replacing non-constructive limit/ultrafilter choices in `RH-PRIME-BANDS.md` items 2–3
and OpenAI ERH §§5.4 & 10.2 with explicit primitive-recursive schedules:

1. **Section 1 — Effective Cut-Slope Selection (`r:cutmask` without `M → ∞`)**:
   - `cutSlope`, `cutSlope_pos`, `cutSlope_clears_budget`:
     `M_cut := quo (num 4 * C² * W) eps + 1` satisfies `4 C² W < eps * M_cut` for every `eps > 0`.
   - `cutSlope_enforces_central_origin`: taking `M_eff := max(cutSlope, quo (2 C) b_min + 1)`
     simultaneously enforces `4 C² W < eps * M_eff` and `2 C < M_eff * b_min` (central clause
     negative at the origin).

2. **Section 2 — Finite Pigeonhole Witness Extraction (No Ultrafilter)**:
   - `sum_fail_two_witness`: if `min(L₀, L₁) ≤ G`, either `L₀ ≤ G` or `L₁ ≤ G`.
   - `sum_fail_four_witness`: 4-term finite witness extraction at gap `G`.
   - `scaled_error_sum_budget`: if `k` terms each satisfy `e_i ≤ err_each` and
     `k * err_each ≤ eps_total`, then the total error fits within `eps_total`.
   - `finite_cut_displacement_vanishes`: for `M_eff` chosen by `cutSlope_of_disp`,
     `M_eff * d ≤ G` forces `d < tol` without taking `M → ∞`.

3. **Section 3 — Explicit Common-Scale Parameter Schedule (`RH-PRIME-BANDS.md` item 3)**:
   - `biniBatchSize m := m * m * m` (`B = m³`, ERH §11.3).
   - `lowDigitPrecision m := pw m (num 100)` (`R = m^{100}`, ERH §12.2).
   - `bini_batch_absorbs_m`: `m ≤ biniBatchSize m` and `m * m ≤ biniBatchSize m` for `m ≥ 1`.
   - `common_scale_exponent_room`: for `m ≥ 1` and `ξ ≥ 1`,
     `m² ≤ m² * m` and `(2 + 12 ξ) ≤ (2 + 50 ξ) < (2 + 60 ξ)`.
   - `effective_common_scale_budget`: if `err_arith * denom ≤ num_a`, `err_geom * denom ≤ num_g`,
     and `num_a + num_g < gain_A * denom` with `denom ≥ 1`, then `err_arith + err_geom < gain_A`.
   - `finitary_erh_contradiction`: plugs the effective common-scale budget directly into
     `ExcessPerLaneMasterSynthesis.master_erh_contradiction` to derive `Fm.bot` at a single
     finite scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.FinitaryCommonScaleAndCutSchedule

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join le_join_left le_join_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.ExcessPerLaneMasterSynthesis
  (master_erh_contradiction)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.PlacedTensorAdelicComparisonAndExcess
  (main_theorem_scale_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Effective cut-slope selection (replacing M → ∞)
-- ============================================================================

/-- Primitive-recursive cut slope `M_cut = ⌊4 C² W / eps⌋ + 1`. -/
def cutSlope (C W eps : PTm n) : PTm n :=
  succ (quo (num 4 * (C * C) * W) eps)

/-- `cutSlope` is always at least `1`. -/
theorem cutSlope_pos (C W eps : PTm n) :
    Γ ⊢[PRAAx] le one (cutSlope C W eps) :=
  Order.succ_le_succ (zero_le _)

/-- Effective integral bound (`main.tex` Lemma `r:cutmask`, finitary form):
for `eps ≥ 1`, `4 C² W < eps * cutSlope C W eps`. -/
theorem cutSlope_clears_budget (C W eps : PTm n)
    (heps : Γ ⊢[PRAAx] le one eps) :
    Γ ⊢[PRAAx] lt (num 4 * (C * C) * W) (eps * cutSlope C W eps) :=
  Division.lt_mul_succ_quo (x := num 4 * (C * C) * W) (Common.pos_of_one_le heps)

/-- Simultaneous effective cut slope enforcing both the integral budget `4 C² W < eps * M_eff`
and central-origin negativity `2 C < M_eff * b_min`. -/
theorem cutSlope_enforces_central_origin (C W eps b_min : PTm n)
    (heps : Γ ⊢[PRAAx] le one eps)
    (hb : Γ ⊢[PRAAx] le one b_min) :
    let M_eff := join (cutSlope C W eps) (succ (quo (num 2 * C) b_min))
    Γ ⊢[PRAAx]
      lt (num 4 * (C * C) * W) (eps * M_eff) ⋏
      lt (num 2 * C) (M_eff * b_min) := by
  let M_eff := join (cutSlope C W eps) (succ (quo (num 2 * C) b_min))
  have h1 : Γ ⊢[PRAAx] lt (num 4 * (C * C) * W) (eps * M_eff) :=
    lt_of_lt_of_le (cutSlope_clears_budget C W eps heps)
      (mul_le_mul_left eps (le_join_left _ _))
  have h2_base : Γ ⊢[PRAAx] lt (num 2 * C) (b_min * succ (quo (num 2 * C) b_min)) :=
    Division.lt_mul_succ_quo (x := num 2 * C) (Common.pos_of_one_le hb)
  have h2 : Γ ⊢[PRAAx] lt (num 2 * C) (M_eff * b_min) :=
    lt_of_lt_of_le
      (lt_congr (.eqRefl _) (mul_comm b_min _) h2_base)
      (mul_le_mul_right b_min (le_join_right _ _))
  exact .andI h1 h2

-- ============================================================================
-- Section 2: Finite pigeonhole witness extraction (no ultrafilter)
-- ============================================================================

/-- 2-term finite failure witness at gap `G`. -/
theorem sum_fail_two_witness {L0 L1 G : PTm n}
    (hfail : Γ ⊢[PRAAx] le (meet L0 L1) G) :
    Γ ⊢[PRAAx] le L0 G ⋎ le L1 G :=
  .orE (le_total L0 L1)
    (.orI₁ (le_congr (meet_left Prf.hyp0) (.eqRefl G) hfail.wk))
    (.orI₂ (le_congr (meet_right Prf.hyp0) (.eqRefl G) hfail.wk))

/-- 4-term finite failure witness at gap `G`. -/
theorem sum_fail_four_witness {L0 L1 L2 L3 G : PTm n}
    (hfail : Γ ⊢[PRAAx] le (meet (meet L0 L1) (meet L2 L3)) G) :
    Γ ⊢[PRAAx] (le L0 G ⋎ le L1 G) ⋎ (le L2 G ⋎ le L3 G) :=
  .orE (sum_fail_two_witness hfail)
    (.orI₁ (sum_fail_two_witness Prf.hyp0))
    (.orI₂ (sum_fail_two_witness Prf.hyp0))

/-- Finite scaled error-sum budget for concatenating `k` requests. -/
theorem scaled_error_sum_budget {e0 e1 e2 e3 err_each eps_total : PTm n}
    (h0 : Γ ⊢[PRAAx] le e0 err_each)
    (h1 : Γ ⊢[PRAAx] le e1 err_each)
    (h2 : Γ ⊢[PRAAx] le e2 err_each)
    (h3 : Γ ⊢[PRAAx] le e3 err_each)
    (hbud : Γ ⊢[PRAAx] le (num 4 * err_each) eps_total) :
    Γ ⊢[PRAAx] le ((e0 + e1) + (e2 + e3)) eps_total := by
  have h01 : Γ ⊢[PRAAx] le (e0 + e1) (err_each + err_each) :=
    Common.add_le_add h0 h1
  have h23 : Γ ⊢[PRAAx] le (e2 + e3) (err_each + err_each) :=
    Common.add_le_add h2 h3
  have hr : Γ ⊢[PRAAx]
      (err_each + err_each) + (err_each + err_each) ≐ num 4 * err_each := by ipra_ring
  exact le_trans (le_congr (.eqRefl _) hr (Common.add_le_add h01 h23)) hbud

/-- Finitary displacement pinning: if `G < tol * M_eff` and `M_eff * d ≤ G`, then `d < tol`
without passing to `M → ∞`. -/
theorem finite_cut_displacement_vanishes {M_eff d G tol : PTm n}
    (hpin : Γ ⊢[PRAAx] le (M_eff * d) G)
    (hM : Γ ⊢[PRAAx] lt G (M_eff * tol)) :
    Γ ⊢[PRAAx] lt d tol := by
  refine .orE (lt_or_le d tol) Prf.hyp0 ?_
  have hge : (le tol d :: Γ) ⊢[PRAAx] le (M_eff * tol) (M_eff * d) :=
    mul_le_mul_left M_eff Prf.hyp0
  have hbad : (le tol d :: Γ) ⊢[PRAAx] lt G G :=
    lt_of_lt_of_le hM.wk (le_trans hge hpin.wk)
  exact lt_irrefl _ _ hbad

-- ============================================================================
-- Section 3: Explicit common-scale parameter schedule
-- ============================================================================

/-- Bini shared-index batch size `B = m³` (`main.tex` §11.3). -/
def biniBatchSize (m : PTm n) : PTm n :=
  m * m * m

/-- Low-digit precision `R = m^{100}` (`main.tex` §12.2, eq. `a:digitprecision`). -/
def lowDigitPrecision (m : PTm n) : PTm n :=
  pw m (num 100)

/-- For `m ≥ 1`, `m ≤ m² ≤ m³ = biniBatchSize m`. -/
theorem bini_batch_absorbs_m {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le m (m * m) ⋏ le (m * m) (biniBatchSize m) := by
  have hm1 : Γ ⊢[PRAAx] m * one ≐ m := by ipra_ring
  have h1 : Γ ⊢[PRAAx] le m (m * m) :=
    le_congr hm1 (.eqRefl _) (mul_le_mul_left m hm)
  have h2 : Γ ⊢[PRAAx] le (m * m) (biniBatchSize m) := by
    have hmm1 : Γ ⊢[PRAAx] (m * m) * one ≐ m * m := by ipra_ring
    exact le_congr hmm1 (.eqRefl _) (mul_le_mul_left (m * m) hm)
  exact .andI h1 h2

/-- Common-scale exponent room combining `m² ≤ m³` with `2 + 12 ξ ≤ 2 + 50 ξ < 2 + 60 ξ`. -/
theorem common_scale_exponent_room {m xi : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (hxi : Γ ⊢[PRAAx] lt zero xi) :
    Γ ⊢[PRAAx]
      le (m * m) (biniBatchSize m) ⋏
      (le (num 2 + num 12 * xi) (num 2 + num 50 * xi) ⋏
        lt (num 2 + num 50 * xi) (num 2 + num 60 * xi)) :=
  .andI (.andE₂ (bini_batch_absorbs_m hm)) (main_theorem_scale_budget hxi)

/-- Effective common-scale budget comparison clearing a positive denominator `denom ≥ 1`. -/
theorem effective_common_scale_budget
    {err_arith err_geom gain_A num_a num_g denom : PTm n}
    (_hd : Γ ⊢[PRAAx] le one denom)
    (ha : Γ ⊢[PRAAx] le (err_arith * denom) num_a)
    (hg : Γ ⊢[PRAAx] le (err_geom * denom) num_g)
    (hgap : Γ ⊢[PRAAx] lt (num_a + num_g) (gain_A * denom)) :
    Γ ⊢[PRAAx] lt (err_arith + err_geom) gain_A := by
  have hsum : Γ ⊢[PRAAx] lt ((err_arith + err_geom) * denom) (gain_A * denom) := by
    have hl : Γ ⊢[PRAAx]
        (err_arith + err_geom) * denom ≐ err_arith * denom + err_geom * denom := by ipra_ring
    exact lt_of_le_of_lt (le_congr hl.eqSymm (.eqRefl _) (Common.add_le_add ha hg)) hgap
  refine .orE (lt_or_le (err_arith + err_geom) gain_A) Prf.hyp0 ?_
  have hge : (le gain_A (err_arith + err_geom) :: Γ) ⊢[PRAAx]
      le (gain_A * denom) ((err_arith + err_geom) * denom) :=
    mul_le_mul_right denom Prf.hyp0
  have hbad : (le gain_A (err_arith + err_geom) :: Γ) ⊢[PRAAx]
      lt (gain_A * denom) (gain_A * denom) :=
    lt_of_le_of_lt hge hsum.wk
  exact lt_irrefl _ _ hbad

/-- Finitary master contradiction at a single common scale, feeding the effective budget
directly into `ExcessPerLaneMasterSynthesis.master_erh_contradiction`. -/
theorem finitary_erh_contradiction
    {n_lanes J_plus H_T B_low err_arith err_geom gain_A num_a num_g denom : PTm n}
    (hn : Γ ⊢[PRAAx] le one n_lanes)
    (hd : Γ ⊢[PRAAx] le one denom)
    (hup : Γ ⊢[PRAAx] le (monus J_plus (H_T + B_low)) (err_arith * n_lanes))
    (hlo : Γ ⊢[PRAAx]
      le (gain_A * n_lanes) (monus J_plus (H_T + B_low) + err_geom * n_lanes))
    (ha : Γ ⊢[PRAAx] le (err_arith * denom) num_a)
    (hg : Γ ⊢[PRAAx] le (err_geom * denom) num_g)
    (hgap : Γ ⊢[PRAAx] lt (num_a + num_g) (gain_A * denom)) :
    Γ ⊢[PRAAx] Fm.bot :=
  master_erh_contradiction hn hup hlo (effective_common_scale_budget hd ha hg hgap)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.FinitaryCommonScaleAndCutSchedule
