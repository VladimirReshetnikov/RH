import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Symmetric-Algebra Pressure, Radial Probes, and Tag Product Separation

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Sections 7–9 (`Pressure and masks for symmetric algebras`, `Radial probes for
finite tensors`, and `Frobenius and the pressure of a product`, `main.tex` lines 3977–5440):

1. **Section 1 — Bose Measure Rescaling & Mask Decomposition (`r:hinge`, `r:rescale`, `r:masks`)**:
   - `hinge_gain_scale_identity`: exact rescaling of the hinge gain,
     `t * (a * s ∸ b) = a * (t * s) ∸ t * b`.
   - `radial_measure_projection_bound`: cleared-denominator tail bound from
     `mass * (t * exp_m1) ≤ 1` and `s₀ ≤ t * exp_m1`.
   - `mask_decomposition_min_bounds`: common lower bound and projections for a three-clause
     mask `min(min(f₀, f₁), f₂)`.
   - `mask_alternative_join_bounds`: combining two alternative mask decompositions via `join`.

2. **Section 2 — Radial Probes & Depth-to-Increment Rules (`t:probe-def`, `t:prules`,
   `t:probe-increment`, `t:completion`)**:
   - `probe_product_depth_subadditive`: convolution bound `conv ≤ f(P₁) + g(P₂)` gives
     `(f * g)(P) ≤ f(P₁) + g(P₂)`.
   - `probe_frobenius_power_depth_scale`: power scaling `q^{j+1} * f_val = q * (q^j * f_val)`.
   - `probe_split_min_le_of_either`: if `f₁ ≤ f` or `f₂ ≤ f`, then `min(f₁, f₂) ≤ f`.
   - `probe_increment_bound_telescoping`: telescoping eq. `(t:probe-increment)` across two probes.
   - `probe_completion_destination_bound`: two-destination completion bound (eq. `(t:completion)`).

3. **Section 3 — Tag Certificates, Frobenius Local Inequality, & Product Tag Separation
   (`r:twotag`, `r:localineq`, `r:exchange`, `r:test`, `r:separatephases`, `r:pairrows`)**:
   - `twotag_profile_lower_and_cases`: eq. `(r:twotag)` minimum profile projections and
     universal lower bound.
   - `tag_degree_marker_charge_identity`: `d = r_sum + j` implies `n * d = n * r_sum + n * j`.
   - `tag_marker_lowered_score_restore`: score restoration in eq. `(r:localineq)` after lowering
     intercepts by `k * β_p`.
   - `tag_exchange_degree_bound`: near-optimum row-total bound from tap-total bound
     (`main.tex` line 5181, eq. `(r:exchange)`).
   - `tag_phase_test_margin_sum`: adding two strict phase-test margins (eq. `(r:test)`).
   - `separate_phases_algebraic_identity`: subtraction-free form of eq. `(r:separatephases)`:
     for `u = u' + X` and `v = v' + Y`, `u v + X Y = X v + Y u + u' v'`.
   - `paired_rows_intercept_strict_order`: strict intercept order in Lemma `r:pairrows`
     after exchanging `v`-row and `v`-tap.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.SymmetricAlgebraPressureAndTagProbes

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join le_join_left le_join_right join_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem le_meet_local {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] le c a) (hb : Γ ⊢[PRAAx] le c b) :
    Γ ⊢[PRAAx] le c (meet a b) :=
  .orE (le_total a b)
    (le_congr (.eqRefl c) (meet_left Prf.hyp0).eqSymm ha.wk)
    (le_congr (.eqRefl c) (meet_right Prf.hyp0).eqSymm hb.wk)

-- ============================================================================
-- Section 1: Bose measure rescaling & mask decomposition
-- ============================================================================

/-- Exact rescaling identity for the hinge gain (`main.tex` §7, eq. `r:hinge`):
`t * (a * s ∸ b) = a * (t * s) ∸ t * b`. -/
theorem hinge_gain_scale_identity (t a s b : PTm n) :
    Γ ⊢[PRAAx] t * monus (a * s) b ≐ monus (a * (t * s)) (t * b) := by
  refine .orE (le_total (a * s) b) ?_ ?_
  · have hz : (le (a * s) b :: Γ) ⊢[PRAAx] monus (a * s) b ≐ zero := Prf.hyp0
    have hl : (le (a * s) b :: Γ) ⊢[PRAAx] t * monus (a * s) b ≐ zero :=
      (congrMul (.eqRefl t) hz).eqTrans (mul_zero t)
    have hmul : (le (a * s) b :: Γ) ⊢[PRAAx] le (t * (a * s)) (t * b) :=
      mul_le_mul_left t Prf.hyp0
    have hcomm : (le (a * s) b :: Γ) ⊢[PRAAx] a * (t * s) ≐ t * (a * s) := by ipra_ring
    have hr : (le (a * s) b :: Γ) ⊢[PRAAx] monus (a * (t * s)) (t * b) ≐ zero :=
      le_congr hcomm.eqSymm (.eqRefl _) hmul
    exact hl.eqTrans hr.eqSymm
  · have hsp : (le b (a * s) :: Γ) ⊢[PRAAx] a * s ≐ b + monus (a * s) b :=
      eq_add_of_le Prf.hyp0
    have hscale : (le b (a * s) :: Γ) ⊢[PRAAx]
        a * (t * s) ≐ t * monus (a * s) b + t * b := by
      have h1 : (le b (a * s) :: Γ) ⊢[PRAAx] a * (t * s) ≐ t * (a * s) := by ipra_ring
      have h2 := congrMul (.eqRefl t) hsp
      have h3 : (le b (a * s) :: Γ) ⊢[PRAAx]
          t * (b + monus (a * s) b) ≐ t * monus (a * s) b + t * b := by ipra_ring
      exact h1.eqTrans (h2.eqTrans h3)
    exact ((congrMonus hscale (.eqRefl (t * b))).eqTrans
      (add_monus (t * monus (a * s) b) (t * b))).eqSymm

/-- Cleared-denominator radial tail bound (`main.tex` §7, Lemma `r:rescale`):
if `mass * (t * exp_m1) ≤ 1` and `s₀ ≤ t * exp_m1`, then `mass * s₀ ≤ 1`. -/
theorem radial_measure_projection_bound {mass t exp_m1 s0 : PTm n}
    (htail : Γ ⊢[PRAAx] le (mass * (t * exp_m1)) one)
    (hstep : Γ ⊢[PRAAx] le s0 (t * exp_m1)) :
    Γ ⊢[PRAAx] le (mass * s0) one :=
  le_trans (mul_le_mul_left mass hstep) htail

/-- Universal lower bound and clause projections for a three-clause mask
`min(min(f₀, f₁), f₂)` (`main.tex` §7, Definition of read by decomposition). -/
theorem mask_decomposition_min_bounds {g f0 f1 f2 : PTm n}
    (h0 : Γ ⊢[PRAAx] le g f0)
    (h1 : Γ ⊢[PRAAx] le g f1)
    (h2 : Γ ⊢[PRAAx] le g f2) :
    Γ ⊢[PRAAx]
      le g (meet (meet f0 f1) f2) ⋏
      le (meet (meet f0 f1) f2) f0 ⋏
      le (meet (meet f0 f1) f2) f1 ⋏
      le (meet (meet f0 f1) f2) f2 :=
  .andI (le_meet_local (le_meet_local h0 h1) h2)
    (.andI (le_trans (meet_le_left _ _) (meet_le_left _ _))
      (.andI (le_trans (meet_le_left _ _) (meet_le_right _ _))
        (meet_le_right _ _)))

/-- Alternative expressions in a read by decomposition combine via `join`
(`main.tex` §7). -/
theorem mask_alternative_join_bounds {g1 g2 h1 h2 upper : PTm n}
    (hg : Γ ⊢[PRAAx] le (meet g1 g2) upper)
    (hh : Γ ⊢[PRAAx] le (meet h1 h2) upper) :
    Γ ⊢[PRAAx]
      le (meet g1 g2) (join (meet g1 g2) (meet h1 h2)) ⋏
      le (meet h1 h2) (join (meet g1 g2) (meet h1 h2)) ⋏
      le (join (meet g1 g2) (meet h1 h2)) upper :=
  .andI (le_join_left _ _) (.andI (le_join_right _ _) (join_le hg hh))

-- ============================================================================
-- Section 2: Radial probes & depth-to-increment rules
-- ============================================================================

/-- Infimal-convolution product rule for probe depth (`main.tex` §8, Definition `t:probe-def`
item 3): if `conv ≤ f(P₁) + g(P₂)` and `f_lo ≤ f(P₁)`, `g_lo ≤ g(P₂)` — or simply
`conv` is bounded by every decomposition `f₁ + g₂` — then `conv ≤ f₁ + g₂`. -/
theorem probe_product_depth_subadditive {conv f1 g2 f1' g2' : PTm n}
    (hconv : Γ ⊢[PRAAx] le conv (f1' + g2'))
    (hf : Γ ⊢[PRAAx] le f1' f1)
    (hg : Γ ⊢[PRAAx] le g2' g2) :
    Γ ⊢[PRAAx] le conv (f1 + g2) :=
  le_trans hconv (le_trans (add_le_add_right g2' hf) (add_le_add_left f1 hg))

/-- Frobenius power depth scaling identity (`main.tex` §8, Definition `t:probe-def` item 3):
`q^{j+1} * f_val = q * (q^j * f_val)`. -/
theorem probe_frobenius_power_depth_scale (q j f_val : PTm n) :
    Γ ⊢[PRAAx] pw q (succ j) * f_val ≐ q * (pw q j * f_val) := by
  have h1 : Γ ⊢[PRAAx] pw q (succ j) * f_val ≐ (pw q j * q) * f_val :=
    congrMul (pw_succ q j) (.eqRefl f_val)
  have h2 : Γ ⊢[PRAAx] (pw q j * q) * f_val ≐ q * (pw q j * f_val) := by ipra_ring
  exact h1.eqTrans h2

/-- Split rule condition (`main.tex` §8, Definition `t:probe-def` item 4):
if either `f₁ ≤ f` or `f₂ ≤ f`, then `min(f₁, f₂) ≤ f`. -/
theorem probe_split_min_le_of_either {f1 f2 f : PTm n}
    (heither : Γ ⊢[PRAAx] le f1 f ⋎ le f2 f) :
    Γ ⊢[PRAAx] le (meet f1 f2) f :=
  .orE heither
    (le_trans (meet_le_left f1 f2) Prf.hyp0)
    (le_trans (meet_le_right f1 f2) Prf.hyp0)

/-- Telescoping the probe increment inequality (`main.tex` §8, eq. `t:probe-increment`)
across two consecutive probes. -/
theorem probe_increment_bound_telescoping {C0 C1 C2 I1 I2 : PTm n}
    (h1 : Γ ⊢[PRAAx] le C1 (C0 + I1))
    (h2 : Γ ⊢[PRAAx] le C2 (C1 + I2)) :
    Γ ⊢[PRAAx] le C2 (C0 + (I1 + I2)) := by
  have hchain : Γ ⊢[PRAAx] le C2 ((C0 + I1) + I2) :=
    le_trans h2 (add_le_add_right I2 h1)
  have hr : Γ ⊢[PRAAx] (C0 + I1) + I2 ≐ C0 + (I1 + I2) := add_assoc C0 I1 I2
  exact le_congr (.eqRefl _) hr hchain

/-- Two-destination completion bound (`main.tex` §8, eq. `t:completion`):
if `J' ≤ J_mid + G₁ + G₂` and `J_mid ≤ J + C_L`, then `J' ≤ J + C_L + (G₁ + G₂)`. -/
theorem probe_completion_destination_bound {J' J_mid J C_L G1 G2 : PTm n}
    (hcomp : Γ ⊢[PRAAx] le J' (J_mid + (G1 + G2)))
    (hprobe : Γ ⊢[PRAAx] le J_mid (J + C_L)) :
    Γ ⊢[PRAAx] le J' ((J + C_L) + (G1 + G2)) :=
  le_trans hcomp (add_le_add_right (G1 + G2) hprobe)

-- ============================================================================
-- Section 3: Tag certificates, Frobenius local inequality, & product tags
-- ============================================================================

/-- Universal lower bound and projections for the two-factor tag profile
`min(L_x * K_y, K_x * L_y, K_x(0) + K_y)` (`main.tex` §9, eq. `r:twotag`). -/
theorem twotag_profile_lower_and_cases {m LK KL KK : PTm n}
    (h1 : Γ ⊢[PRAAx] le m LK)
    (h2 : Γ ⊢[PRAAx] le m KL)
    (h3 : Γ ⊢[PRAAx] le m KK) :
    Γ ⊢[PRAAx]
      le m (meet (meet LK KL) KK) ⋏
      le (meet (meet LK KL) KK) LK ⋏
      le (meet (meet LK KL) KK) KL ⋏
      le (meet (meet LK KL) KK) KK :=
  mask_decomposition_min_bounds h1 h2 h3

/-- Marker degree balance for a tag-`n` mask (`main.tex` §9.2):
if `d = r_sum + j`, then `n_tag * d = n_tag * r_sum + n_tag * j`. -/
theorem tag_degree_marker_charge_identity {n_tag d r_sum j : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ r_sum + j) :
    Γ ⊢[PRAAx] n_tag * d ≐ n_tag * r_sum + n_tag * j :=
  (congrMul (.eqRefl n_tag) hd).eqTrans (mul_add n_tag r_sum j)

/-- Score restoration in the tag pressure inequality (`main.tex` §9.2, eq. `r:localineq`):
if `R_plus + k_beta ≤ R_base` and `R_base ≤ R_minus + k_beta + err`, then
`R_plus ≤ R_minus + err`. -/
theorem tag_marker_lowered_score_restore {R_plus R_base R_minus k_beta err : PTm n}
    (hdrop : Γ ⊢[PRAAx] le (R_plus + k_beta) R_base)
    (hcmp : Γ ⊢[PRAAx] le R_base (R_minus + k_beta + err)) :
    Γ ⊢[PRAAx] le R_plus (R_minus + err) := by
  have hchain : Γ ⊢[PRAAx] le (R_plus + k_beta) (R_minus + k_beta + err) :=
    le_trans hdrop hcmp
  have hr : Γ ⊢[PRAAx] R_minus + k_beta + err ≐ (R_minus + err) + k_beta := by ipra_ring
  exact le_of_add_le_add_right (c := k_beta) (le_congr (.eqRefl _) hr hchain)

/-- Near-optimum degree bound for the row/tap exchange (`main.tex` §9.2, eq. `r:exchange`):
if `ε * d_sum ≤ t * N * (1 + C_log)` and `r_sum ≤ d_sum`, then
`ε * r_sum ≤ t * N * (1 + C_log)`. -/
theorem tag_exchange_degree_bound {eps r_sum d_sum t N C_log : PTm n}
    (htap : Γ ⊢[PRAAx] le (eps * d_sum) (t * N * (one + C_log)))
    (hrow : Γ ⊢[PRAAx] le r_sum d_sum) :
    Γ ⊢[PRAAx] le (eps * r_sum) (t * N * (one + C_log)) :=
  le_trans (mul_le_mul_left eps hrow) htap

/-- Adding two strict phase-test margins (`main.tex` §9.2, eq. `r:test`):
`a * β_p < L₁ + G₁` and `b * β_p < L₂ + G₂` imply
`(a + b) * β_p < (L₁ + L₂) + (G₁ + G₂)`. -/
theorem tag_phase_test_margin_sum {a b beta L1 G1 L2 G2 : PTm n}
    (h1 : Γ ⊢[PRAAx] lt (a * beta) (L1 + G1))
    (h2 : Γ ⊢[PRAAx] lt (b * beta) (L2 + G2)) :
    Γ ⊢[PRAAx] lt ((a + b) * beta) ((L1 + L2) + (G1 + G2)) := by
  have hlt1 : Γ ⊢[PRAAx] lt (a * beta + b * beta) ((L1 + G1) + b * beta) :=
    le_congr (succ_add (a * beta) (b * beta)) (.eqRefl _) (add_le_add_right (b * beta) h1)
  have hsum : Γ ⊢[PRAAx] lt (a * beta + b * beta) ((L1 + G1) + (L2 + G2)) :=
    lt_of_lt_of_le hlt1 (add_le_add_left (L1 + G1) (le_of_lt h2))
  have hl : Γ ⊢[PRAAx] (a + b) * beta ≐ a * beta + b * beta := add_mul a b beta
  have hr : Γ ⊢[PRAAx] (L1 + G1) + (L2 + G2) ≐ (L1 + L2) + (G1 + G2) := by ipra_ring
  exact lt_congr hl.eqSymm hr hsum

/-- Subtraction-free form of the phase-separation identity (`main.tex` §9.3,
eq. `r:separatephases`, `-(u - X)(v - Y) + X Y = -u v + X v + Y u`):
if `u = u' + X` and `v = v' + Y`, then `u * v + X * Y = X * v + Y * u + u' * v'`. -/
theorem separate_phases_algebraic_identity {u v u' v' X Y : PTm n}
    (hu : Γ ⊢[PRAAx] u ≐ u' + X)
    (hv : Γ ⊢[PRAAx] v ≐ v' + Y) :
    Γ ⊢[PRAAx] u * v + X * Y ≐ X * v + Y * u + u' * v' := by
  have hl : Γ ⊢[PRAAx] u * v + X * Y ≐ (u' + X) * (v' + Y) + X * Y :=
    congrAdd (congrMul hu hv) (.eqRefl (X * Y))
  have hr : Γ ⊢[PRAAx]
      X * v + Y * u + u' * v' ≐ X * (v' + Y) + Y * (u' + X) + u' * v' :=
    congrAdd (congrAdd (congrMul (.eqRefl X) hv) (congrMul (.eqRefl Y) hu))
      (.eqRefl (u' * v'))
  have hmid : Γ ⊢[PRAAx]
      (u' + X) * (v' + Y) + X * Y ≐ X * (v' + Y) + Y * (u' + X) + u' * v' := by
    ipra_ring
  exact hl.eqTrans (hmid.eqTrans hr.eqSymm)

/-- Strict intercept order after exchanging `v`-row and `v`-tap in Lemma `r:pairrows`
(`main.tex` §9.3): if `B_max < B_rem` (here `B_max = -B(0)` is strictly below the negated
other intercepts), and `B_max < A_0` (`A(0) + B(0) > 0`), then `B_max < min(A_0, B_rem)`. -/
theorem paired_rows_intercept_strict_order {B_max A0 B_rem : PTm n}
    (hAB : Γ ⊢[PRAAx] lt B_max A0)
    (hB : Γ ⊢[PRAAx] lt B_max B_rem) :
    Γ ⊢[PRAAx] lt B_max (meet A0 B_rem) :=
  .orE (le_total A0 B_rem)
    (lt_congr (.eqRefl B_max) (meet_left Prf.hyp0).eqSymm hAB.wk)
    (lt_congr (.eqRefl B_max) (meet_right Prf.hyp0).eqSymm hB.wk)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.SymmetricAlgebraPressureAndTagProbes
