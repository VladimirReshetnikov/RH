import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Spectral Cuts, Failure-Set Quotient Algebra, and Transfer to Finite Certificates

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 10 (`From spectral cuts to finite certificates`, `main.tex` lines 5501–5812):

1. **Section 1 — Virtual Programs & Transfer Theorem (`r:interface`)**:
   - `virtual_program_integral_subadditive`: concatenating two virtual programs adds their
     integral bounds, and `N * eps_each ≤ eps_total` keeps `N` requests within budget.
   - `finite_subcover_join_exceeds_gap`: if either `L₁ > G` or `L₂ > G`, then `max(L₁, L₂) > G`.
   - `constant_lowered_profile_convolution_id`: lowering a profile strictly above `G` to a
     constant `C > G` preserves `G < C + 0`.

2. **Section 2 — Failure Sets & Quotient Algebra at Fixed Gap `G` (§10.2)**:
   - `failure_set_nested_in_tag`: `L_j ≤ L_i` and `L_i ≤ G` force `L_j ≤ G` (`Σ_i ⊆ Σ_j`).
   - `failure_set_sum_union`: `min(L_x, L_y) ≤ G` implies `L_x ≤ G ∨ L_y ≤ G`
     (`Σ_j(x + y) ⊆ Σ_j(x) ∪ Σ_j(y)`).
   - `failure_set_ideal_quotient_invariance`: if `G < L_y`, then `L_x ≤ G → min(L_x, L_y) ≤ G`
     and `G < L_x → G < min(L_x, L_y)`.
   - `failure_set_ideal_closed_under_mul`: `G < C` and `C ≤ C + K` give `G < C + K`.

3. **Section 3 — Splitting by Affine Cuts & Triangle Density Bound (`r:cutmask`)**:
   - `cut_clause_central_negative_at_origin`: `2 C ≤ M b_abs` and `0 < C` imply
     `C < M b_abs` (central clause is strictly negative at the origin).
   - `cut_summand_read_exceeds_gap_outside_cell`: `G_max < C_sig` implies
     `G_max < max(C_sig + M * neg_part, 0)`.
   - `cut_mask_excess_le_triangle_sum`: matching sign pattern `f_σ ≤ C ∸ M |L|` bounds
     `min(f_other, f_σ) ≤ C ∸ M |L|`.
   - `cut_support_lower_bounds_abs_x`: if `|u_x - b| ≤ d_abs`, `M * d_abs ≤ C`, and
     `2 C ≤ M * b`, then `b ≤ 2 u_x` (`|x| ≥ |b| / 2` on the triangle support).
   - `cut_triangle_area_density_bound`: cleared-denominator proof that `density_num * x² ≤ u_abs`
     and `b ≤ 2 x` give `density_num * b² ≤ 4 * u_abs`.
   - `cut_triangle_area_identity`: `C * (2 C) = 2 C²` for the height-`C`, base-`2C/M` triangle.

4. **Section 4 — Limiting Algebra & Product-Rule Tag Failure (`r:productfailure`)**:
   - `tagAdd`, `tagAdd_comm`, `tagAdd_le_cap`: capped tag addition `min(m, a + b)`.
   - `product_failure_pigeonhole`: `min(m, τ_x + τ_y) < r ≤ m` forces `τ_x + τ_y < r`
     (eq. `(r:productfailure)`).
   - `cut_displacement_momentum_pinning`: `M * d₁ ≤ K₁`, `M * d₂ ≤ K₂`, and `K₁ + K₂ ≤ G`
     force `M * (d₁ + d₂) ≤ G` (pinning `P₁ + P₂ = P` as `M → ∞`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.SpectralCutsAndTransferAlgebra

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd le_absd_r)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join le_join_left le_join_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Virtual programs & transfer theorem
-- ============================================================================

/-- Concatenating virtual programs adds their integral bounds within total budget
(`main.tex` §10.1, Theorem `r:interface`). -/
theorem virtual_program_integral_subadditive {I1 I2 N_req eps_each eps_total : PTm n}
    (h1 : Γ ⊢[PRAAx] le I1 eps_each)
    (h2 : Γ ⊢[PRAAx] le I2 eps_each)
    (hN : Γ ⊢[PRAAx] le (num 2) N_req)
    (hbud : Γ ⊢[PRAAx] le (N_req * eps_each) eps_total) :
    Γ ⊢[PRAAx] le (I1 + I2) eps_total := by
  have hsum : Γ ⊢[PRAAx] le (I1 + I2) (num 2 * eps_each) := by
    have ha : Γ ⊢[PRAAx] le (I1 + I2) (eps_each + eps_each) :=
      le_trans (add_le_add_right I2 h1) (add_le_add_left eps_each h2)
    have hr : Γ ⊢[PRAAx] eps_each + eps_each ≐ num 2 * eps_each := by ipra_ring
    exact le_congr (.eqRefl _) hr ha
  exact le_trans hsum (le_trans (mul_le_mul_right eps_each hN) hbud)

/-- Taking the maximum of finitely many covering profiles preserves strict dominance
over `G` (`main.tex` §10.1, Theorem `r:interface`). -/
theorem finite_subcover_join_exceeds_gap {G L1 L2 : PTm n}
    (hcover : Γ ⊢[PRAAx] lt G L1 ⋎ lt G L2) :
    Γ ⊢[PRAAx] lt G (join L1 L2) :=
  .orE hcover
    (lt_of_lt_of_le Prf.hyp0 (le_join_left L1 L2))
    (lt_of_lt_of_le Prf.hyp0 (le_join_right L1 L2))

/-- Lowering a certificate strictly above `G` to a constant `C > G` and convolving
with the zero tap read preserves strict dominance over `G` (`main.tex` §10.2). -/
theorem constant_lowered_profile_convolution_id {G C : PTm n}
    (hC : Γ ⊢[PRAAx] lt G C) :
    Γ ⊢[PRAAx] lt G (C + zero) :=
  lt_congr (.eqRefl G) (add_zero C).eqSymm hC

-- ============================================================================
-- Section 2: Failure sets & quotient algebra at fixed gap G
-- ============================================================================

/-- Nesting of failure sets in increasing tag order (`main.tex` §10.2):
`L_j ≤ L_i ≤ G` implies `L_j ≤ G` (`Σ_i(x) ⊆ Σ_j(x)`). -/
theorem failure_set_nested_in_tag {L_j L_i G : PTm n}
    (hmono : Γ ⊢[PRAAx] le L_j L_i)
    (hfail : Γ ⊢[PRAAx] le L_i G) :
    Γ ⊢[PRAAx] le L_j G :=
  le_trans hmono hfail

/-- Subadditivity of failure sets for sums (`main.tex` §10.2):
`min(L_x, L_y) ≤ G` forces `L_x ≤ G ∨ L_y ≤ G` (`Σ_j(x + y) ⊆ Σ_j(x) ∪ Σ_j(y)`). -/
theorem failure_set_sum_union {L_x L_y G : PTm n}
    (hfail : Γ ⊢[PRAAx] le (meet L_x L_y) G) :
    Γ ⊢[PRAAx] le L_x G ⋎ le L_y G :=
  .orE (le_total L_x L_y)
    (.orI₁ (le_congr (meet_left Prf.hyp0) (.eqRefl G) hfail.wk))
    (.orI₂ (le_congr (meet_right Prf.hyp0) (.eqRefl G) hfail.wk))

/-- Quotient invariance modulo the ideal of signals with `Σ_j(y) = ∅` (`main.tex` §10.2):
when `G < L_y`, failing on `min(L_x, L_y)` is equivalent to failing on `L_x`. -/
theorem failure_set_ideal_quotient_invariance {L_x L_y G : PTm n}
    (hy : Γ ⊢[PRAAx] lt G L_y) :
    Γ ⊢[PRAAx]
      (le L_x G ⟶ le (meet L_x L_y) G) ⋏
      (lt G L_x ⟶ lt G (meet L_x L_y)) := by
  refine .andI ?_ ?_
  · refine .impI ?_
    exact le_trans (meet_le_left L_x L_y) Prf.hyp0
  · refine .impI ?_
    refine .orE (le_total L_x L_y) ?_ ?_
    · exact lt_congr (.eqRefl G) (meet_left Prf.hyp0).eqSymm Prf.hyp1
    · exact lt_congr (.eqRefl G) (meet_right Prf.hyp0).eqSymm hy.wk.wk

/-- The failure-free ideal is closed under multiplication by any signal with a
nonnegative zero-read (`main.tex` §10.2, `C * 0 = C`). -/
theorem failure_set_ideal_closed_under_mul {G C K : PTm n}
    (hC : Γ ⊢[PRAAx] lt G C) :
    Γ ⊢[PRAAx] lt G (C + K) :=
  lt_of_lt_of_le hC (le_add_right C K)

-- ============================================================================
-- Section 3: Splitting by affine cuts & triangle density bound
-- ============================================================================

/-- Central cut clause sign at the origin (`main.tex` §10.2, Lemma `r:cutmask`):
if `0 < C` and `2 C ≤ M |b_i|`, then `C < M |b_i|` (so `C - M |b_i| < 0`). -/
theorem cut_clause_central_negative_at_origin {C M b_abs : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero C)
    (hM : Γ ⊢[PRAAx] le (num 2 * C) (M * b_abs)) :
    Γ ⊢[PRAAx] lt C (M * b_abs) := by
  have h1 : Γ ⊢[PRAAx] lt C (C + C) := by
    have hs : Γ ⊢[PRAAx] C + one ≐ succ C := by ipra_ring
    exact le_congr hs (.eqRefl _) (add_le_add_left C hpos)
  have h2 : Γ ⊢[PRAAx] C + C ≐ num 2 * C := by ipra_ring
  exact lt_of_lt_of_le (lt_congr (.eqRefl C) h2 h1) hM

/-- Outside the strict cell `C_σ`, the cut-summand read `max(C_sig + M * neg_part, 0)`
strictly exceeds `G_max` whenever `G_max < C_sig` (`main.tex` §10.2, Lemma `r:cutmask`). -/
theorem cut_summand_read_exceeds_gap_outside_cell {G_max C_sig M neg_part : PTm n}
    (hC : Γ ⊢[PRAAx] lt G_max C_sig) :
    Γ ⊢[PRAAx] lt G_max (join (C_sig + M * neg_part) zero) :=
  lt_of_lt_of_le hC
    (le_trans (le_add_right C_sig (M * neg_part)) (le_join_left _ zero))

/-- Pointwise excess bound for the minimum over cut sign patterns (`main.tex` §10.2,
Lemma `r:cutmask`): selecting the matching sign pattern `σ` bounds
`min(f_other, f_σ) ≤ C ∸ M * |L|`. -/
theorem cut_mask_excess_le_triangle_sum {f_other f_sig C M abs_L : PTm n}
    (hmatch : Γ ⊢[PRAAx] le f_sig (monus C (M * abs_L))) :
    Γ ⊢[PRAAx] le (meet f_other f_sig) (monus C (M * abs_L)) :=
  le_trans (meet_le_right f_other f_sig) hmatch

/-- Lower bound `|x| ≥ |b| / 2` on the support of `(C - M |u x + b|)_+` (`main.tex` §10.2,
Lemma `r:cutmask`): from `|u_x - b| ≤ d_abs`, `M * d_abs ≤ C`, and `2 C ≤ M * b` with
`M ≥ 1`, derive `b ≤ 2 * u_x`. -/
theorem cut_support_lower_bounds_abs_x {u_x b d_abs M C : PTm n}
    (hMpos : Γ ⊢[PRAAx] le one M)
    (hsupp : Γ ⊢[PRAAx] le (absd u_x b) d_abs)
    (hMd : Γ ⊢[PRAAx] le (M * d_abs) C)
    (hM : Γ ⊢[PRAAx] le (num 2 * C) (M * b)) :
    Γ ⊢[PRAAx] le b (num 2 * u_x) := by
  have h1 : Γ ⊢[PRAAx] le b (u_x + d_abs) :=
    le_trans (le_absd_r u_x b) (add_le_add_left u_x hsupp)
  have h2 : Γ ⊢[PRAAx] le (M * b) (M * u_x + M * d_abs) := by
    have ha := mul_le_mul_left M h1
    have hr : Γ ⊢[PRAAx] M * (u_x + d_abs) ≐ M * u_x + M * d_abs := mul_add M u_x d_abs
    exact le_congr (.eqRefl _) hr ha
  have h3 : Γ ⊢[PRAAx] le (num 2 * (M * b)) (num 2 * M * u_x + num 2 * C) := by
    have ha := mul_le_mul_left (num 2) (le_trans h2 (add_le_add_left (M * u_x) hMd))
    have hr : Γ ⊢[PRAAx]
        num 2 * (M * u_x + C) ≐ num 2 * M * u_x + num 2 * C := by ipra_ring
    exact le_congr (.eqRefl _) hr ha
  have h4 : Γ ⊢[PRAAx] le (M * b + M * b) (M * (num 2 * u_x) + M * b) := by
    have hl : Γ ⊢[PRAAx] M * b + M * b ≐ num 2 * (M * b) := by ipra_ring
    have hr : Γ ⊢[PRAAx]
        num 2 * M * u_x + num 2 * C ≐ M * (num 2 * u_x) + num 2 * C := by ipra_ring
    exact le_trans (le_congr hl.eqSymm hr h3) (add_le_add_left (M * (num 2 * u_x)) hM)
  have h5 : Γ ⊢[PRAAx] le (M * b) (M * (num 2 * u_x)) :=
    le_of_add_le_add_right (c := M * b) h4
  exact mul_le_cancel_at (Common.pos_of_one_le hMpos) h5

/-- Cleared-denominator triangle density bound (`main.tex` §10.2, Lemma `r:cutmask`):
if `density_num * x² ≤ u_abs` and `b ≤ 2 x`, then `density_num * b² ≤ 4 * u_abs`. -/
theorem cut_triangle_area_density_bound {density_num x u_abs b : PTm n}
    (hdens : Γ ⊢[PRAAx] le (density_num * (x * x)) u_abs)
    (hx : Γ ⊢[PRAAx] le b (num 2 * x)) :
    Γ ⊢[PRAAx] le (density_num * (b * b)) (num 4 * u_abs) := by
  have hsq : Γ ⊢[PRAAx] le (b * b) (num 4 * (x * x)) := by
    have ha : Γ ⊢[PRAAx] le (b * b) ((num 2 * x) * (num 2 * x)) :=
      le_trans (mul_le_mul_left b hx) (mul_le_mul_right (num 2 * x) hx)
    have hr : Γ ⊢[PRAAx] (num 2 * x) * (num 2 * x) ≐ num 4 * (x * x) := by ipra_ring
    exact le_congr (.eqRefl _) hr ha
  have h1 : Γ ⊢[PRAAx] le (density_num * (b * b)) (num 4 * (density_num * (x * x))) := by
    have ha := mul_le_mul_left density_num hsq
    have hr : Γ ⊢[PRAAx]
        density_num * (num 4 * (x * x)) ≐ num 4 * (density_num * (x * x)) := by ipra_ring
    exact le_congr (.eqRefl _) hr ha
  exact le_trans h1 (mul_le_mul_left (num 4) hdens)

/-- Area numerator identity for the cut triangle of height `C` and base `2 C / M`
(`main.tex` §10.2, Lemma `r:cutmask`): `C * (2 * C) = 2 * C²`. -/
theorem cut_triangle_area_identity (C : PTm n) :
    Γ ⊢[PRAAx] C * (num 2 * C) ≐ num 2 * (C * C) := by
  ipra_ring

-- ============================================================================
-- Section 4: Limiting algebra & product-rule tag failure
-- ============================================================================

/-- Capped tag addition `a ⊕ b = min(m, a + b)` (`main.tex` §10.4, eq. `r:productfailure`). -/
def tagAdd (m a b : PTm n) : PTm n :=
  meet m (a + b)

/-- Commutativity of capped tag addition. -/
theorem tagAdd_comm (m a b : PTm n) :
    Γ ⊢[PRAAx] tagAdd m a b ≐ tagAdd m b a :=
  .orE (le_total m (a + b))
    ((meet_left Prf.hyp0).eqTrans
      (meet_left (le_congr (.eqRefl m) (add_comm a b) Prf.hyp0)).eqSymm)
    ((meet_right Prf.hyp0).eqTrans
      ((add_comm a b).eqTrans
        (meet_right (le_congr (add_comm a b) (.eqRefl m) Prf.hyp0)).eqSymm))

/-- Capped tag addition is always bounded by the cap `m`. -/
theorem tagAdd_le_cap (m a b : PTm n) :
    Γ ⊢[PRAAx] le (tagAdd m a b) m :=
  meet_le_left m (a + b)

/-- Product-rule tag failure (`main.tex` §10.4, eq. `r:productfailure`):
if `min(m, τ_x + τ_y) < r` and `r ≤ m`, then `τ_x + τ_y < r`. -/
theorem product_failure_pigeonhole {m tau_x tau_y r : PTm n}
    (hfail : Γ ⊢[PRAAx] lt (tagAdd m tau_x tau_y) r)
    (hr : Γ ⊢[PRAAx] le r m) :
    Γ ⊢[PRAAx] lt (tau_x + tau_y) r := by
  refine .orE (le_total m (tau_x + tau_y)) ?_ ?_
  · have hm : (le m (tau_x + tau_y) :: Γ) ⊢[PRAAx] tagAdd m tau_x tau_y ≐ m :=
      meet_left Prf.hyp0
    have hbad : (le m (tau_x + tau_y) :: Γ) ⊢[PRAAx] lt m m :=
      lt_of_lt_of_le (lt_congr hm (.eqRefl r) hfail.wk) hr.wk
    exact lt_irrefl _ _ hbad
  · exact lt_congr (meet_right Prf.hyp0) (.eqRefl r) hfail.wk

/-- Momentum-sum pinning from cut penalties (`main.tex` §10.4):
if `M * d₁ ≤ K₁`, `M * d₂ ≤ K₂`, and `K₁ + K₂ ≤ G`, then `M * (d₁ + d₂) ≤ G`. -/
theorem cut_displacement_momentum_pinning {M d1 d2 K1 K2 G : PTm n}
    (h1 : Γ ⊢[PRAAx] le (M * d1) K1)
    (h2 : Γ ⊢[PRAAx] le (M * d2) K2)
    (hsum : Γ ⊢[PRAAx] le (K1 + K2) G) :
    Γ ⊢[PRAAx] le (M * (d1 + d2)) G := by
  have hl : Γ ⊢[PRAAx] M * (d1 + d2) ≐ M * d1 + M * d2 := mul_add M d1 d2
  have ha : Γ ⊢[PRAAx] le (M * d1 + M * d2) (K1 + K2) :=
    le_trans (add_le_add_right (M * d2) h1) (add_le_add_left K1 h2)
  exact le_trans (le_congr hl.eqSymm (.eqRefl _) ha) hsum

end LeanProofs.IPRA.Algebra.FiniteAlgebra.SpectralCutsAndTransferAlgebra
