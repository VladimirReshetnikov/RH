import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Finite Value Reads, Baseline Normalization, and Knowledge Rules

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 6 (`Reading a finite value`, `main.tex` lines 3053–3606):

1. **Section 1 — Reveal Increment & Convex-Hull Extensions (`t:reveal`)**:
   - `reveal_convex_hull_zero_increment`: if `h_V ≤ h_K`, then `join h_K h_V = h_K` and
     `join h_K h_V ∸ h_K = 0`.
   - `reveal_label_upper_bound`: revealing a `d`-ary label from `S` to `R` (`W_S ≤ W_R`)
     gives `J(T') ≤ J(T) + (W_R ∸ W_S) * log_d` and `J(T') ∸ J(T) ≤ (W_R ∸ W_S) * log_d`.
   - `reveal_two_step_subadditive`: telescoping reveal bounds across `S ⊆ R₁ ⊆ R₂`.

2. **Section 2 — Additive Sharing Baseline & Independent Diagonal Reads (`t:baseline`,
   `t:read`, `t:diagonalread`)**:
   - `read_baseline_identity`: `B = (∑ h_K ∸ f) * log_G` satisfies `B + f * log_G = ∑ h_K * log_G`
     whenever `f ≤ ∑ h_K`.
   - `read_available_decomposition_zero`: subtracting available shares `v_i` leaves normalized
     increment `0` (`J_new = J_old + B`).
   - `read_zero_profile_free`: reading at `f = 0` gives baseline `∑ h_K * log_G` and zero increment.
   - `read_profile_monotone_gap`: increasing a read profile from `f` to `g` increases the
     increment by at most `(g ∸ f) * log_G`.
   - `read_joint_two_scale_convexity`: two-point midpoint convexity for scaled read increments
     `2 * inc_mid ≤ inc_1 + inc_2` when `2 * B_mid = B_1 + B_2` and `2 * J_mid ≤ J_1 + J_2`.
   - `diagonal_read_exact_increment`: Corollary `t:diagonalread`,
     `f ∸ min(f, h_U) = f ∸ h_U` (the exact integrand of `∫ (f - h_U)_+ dμ`).
   - `diagonal_read_fresh_origin_exact`: when `h_U = 0` (fresh label at `O`),
     `f ∸ min(f, 0) = f`.
   - `diagonal_read_covered_zero`: when `f ≤ h_U`, `f ∸ min(f, h_U) = 0`.

3. **Section 3 — Marginal Increment & Knowledge Rules (`t:marginal`, `t:knowledge`)**:
   - `marginal_increment_free_bound`: Lemma `t:marginal` order-swap bound,
     `J(A₁) ∸ J(A₀) ≤ J(F₁) ∸ J(F₀)` from `J(A₁) + J(F₀) ≤ J(A₀) + J(F₁)`.
   - `knowledge_sum_rule_meet`: combining known profiles `f, g` for a sum yields `min(f, g)`,
     which is bounded by both inputs and dominates any common lower bound.
   - `knowledge_alt_rule_join`: combining two derivations of the same signal on `f, g` yields
     `max(f, g)`, dominating both and bounded by any common upper bound.
   - `knowledge_monotone_decrease`: decreasing a profile from `f` to `g ≤ f` preserves any
     zero-increment upper bound `inc_f = 0`.
   - `knowledge_order_swap_free`: if appending inputs `I` is free (`J_I = J_0`) and then
     reading conclusion `C` is free (`J_IC = J_I`), then reading `C` first is also free
     whenever `J_0 ≤ J_C ≤ J_IC`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.FiniteValueReadsAndKnowledgeRules

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join join_left le_join_left le_join_right join_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem le_meet_local {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] le c a) (hb : Γ ⊢[PRAAx] le c b) :
    Γ ⊢[PRAAx] le c (meet a b) :=
  .orE (le_total a b)
    (le_congr (.eqRefl c) (meet_left Prf.hyp0).eqSymm ha.wk)
    (le_congr (.eqRefl c) (meet_right Prf.hyp0).eqSymm hb.wk)

-- ============================================================================
-- Section 1: Reveal increment & convex-hull extensions
-- ============================================================================

/-- Extending copies to a point in the convex hull adds zero support width
(`main.tex` §6.1, Lemma `t:reveal`): if `h_V ≤ h_K`, then `max(h_K, h_V) = h_K`
and `max(h_K, h_V) ∸ h_K = 0`. -/
theorem reveal_convex_hull_zero_increment {h_K h_V : PTm n}
    (hin : Γ ⊢[PRAAx] le h_V h_K) :
    Γ ⊢[PRAAx] join h_K h_V ≐ h_K ⋏ monus (join h_K h_V) h_K ≐ zero := by
  have hj : Γ ⊢[PRAAx] join h_K h_V ≐ h_K := join_left hin
  exact .andI hj (le_congr hj.eqSymm (.eqRefl h_K) (le_refl h_K))

/-- Reveal increment upper bound (`main.tex` §6.1, Lemma `t:reveal`):
if `J(T') ≤ J(T) + (W_R ∸ W_S) * log_d`, then `J(T') ∸ J(T) ≤ (W_R ∸ W_S) * log_d`. -/
theorem reveal_label_upper_bound {J_T J_T' W_S W_R log_d : PTm n}
    (hrev : Γ ⊢[PRAAx] le J_T' (J_T + monus W_R W_S * log_d)) :
    Γ ⊢[PRAAx] le (monus J_T' J_T) (monus W_R W_S * log_d) := by
  refine .orE (le_total J_T' J_T) ?_ ?_
  · have hz : (le J_T' J_T :: Γ) ⊢[PRAAx] monus J_T' J_T ≐ zero := Prf.hyp0
    exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · have hsp : (le J_T J_T' :: Γ) ⊢[PRAAx] J_T' ≐ monus J_T' J_T + J_T :=
      (eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _)
    exact le_of_add_le_add_right (c := J_T)
      (le_congr hsp (add_comm J_T _) hrev.wk)

/-- Two-step subadditivity of reveal bounds along `W_S ≤ W_R1 ≤ W_R2`
(`main.tex` §6.1, Lemma `t:reveal`). -/
theorem reveal_two_step_subadditive {J0 J1 J2 W_S W_R1 W_R2 log_d : PTm n}
    (hS : Γ ⊢[PRAAx] le W_S W_R1)
    (hR : Γ ⊢[PRAAx] le W_R1 W_R2)
    (h1 : Γ ⊢[PRAAx] le J1 (J0 + monus W_R1 W_S * log_d))
    (h2 : Γ ⊢[PRAAx] le J2 (J1 + monus W_R2 W_R1 * log_d)) :
    Γ ⊢[PRAAx] le J2 (J0 + monus W_R2 W_S * log_d) := by
  have hchain : Γ ⊢[PRAAx]
      le J2 (J0 + (monus W_R1 W_S + monus W_R2 W_R1) * log_d) := by
    have ha : Γ ⊢[PRAAx]
        le J2 ((J0 + monus W_R1 W_S * log_d) + monus W_R2 W_R1 * log_d) :=
      le_trans h2 (add_le_add_right _ h1)
    have hr : Γ ⊢[PRAAx]
        (J0 + monus W_R1 W_S * log_d) + monus W_R2 W_R1 * log_d
          ≐ J0 + (monus W_R1 W_S + monus W_R2 W_R1) * log_d := by ipra_ring
    exact le_congr (.eqRefl _) hr ha
  have hsum : Γ ⊢[PRAAx] monus W_R1 W_S + monus W_R2 W_R1 ≐ monus W_R2 W_S := by
    have hsp1 : Γ ⊢[PRAAx] W_R1 ≐ W_S + monus W_R1 W_S := eq_add_of_le hS
    have hsp2 : Γ ⊢[PRAAx] W_R2 ≐ W_R1 + monus W_R2 W_R1 := eq_add_of_le hR
    have hW2 : Γ ⊢[PRAAx] W_R2 ≐ (monus W_R1 W_S + monus W_R2 W_R1) + W_S := by
      have ha := hsp2.eqTrans (congrAdd hsp1 (.eqRefl _))
      have hr : Γ ⊢[PRAAx]
          (W_S + monus W_R1 W_S) + monus W_R2 W_R1
            ≐ (monus W_R1 W_S + monus W_R2 W_R1) + W_S := by ipra_ring
      exact ha.eqTrans hr
    exact ((congrMonus hW2 (.eqRefl W_S)).eqTrans (add_monus _ W_S)).eqSymm
  exact le_congr (.eqRefl _)
    (congrAdd (.eqRefl J0) (congrMul hsum (.eqRefl log_d))) hchain

-- ============================================================================
-- Section 2: Additive sharing baseline & independent diagonal reads
-- ============================================================================

/-- Exact baseline conservation identity (`main.tex` §6.2, eq. `t:baseline`):
when `f ≤ ∑ h_K`, `(∑ h_K ∸ f) * log_G + f * log_G = ∑ h_K * log_G`. -/
theorem read_baseline_identity {sum_h f log_G : PTm n}
    (hf : Γ ⊢[PRAAx] le f sum_h) :
    Γ ⊢[PRAAx] monus sum_h f * log_G + f * log_G ≐ sum_h * log_G := by
  have h1 : Γ ⊢[PRAAx]
      monus sum_h f * log_G + f * log_G ≐ (f + monus sum_h f) * log_G := by ipra_ring
  exact h1.eqTrans (congrMul (eq_add_of_le hf).eqSymm (.eqRefl log_G))

/-- An available decomposition has zero normalized increment (`main.tex` §6.2,
Theorem `t:read`): if `J_new = J_old + B`, then `J_new ∸ (J_old + B) = 0`. -/
theorem read_available_decomposition_zero {J_new J_old B : PTm n}
    (h : Γ ⊢[PRAAx] J_new ≐ J_old + B) :
    Γ ⊢[PRAAx] monus J_new (J_old + B) ≐ zero :=
  le_congr h.eqSymm (.eqRefl (J_old + B)) (le_refl (J_old + B))

/-- Reading at the zero profile yields full baseline `∑ h_K * log_G` and zero increment
(`main.tex` §6.2, Theorem `t:read` item 3). -/
theorem read_zero_profile_free {sum_h log_G J_old J_new : PTm n}
    (h : Γ ⊢[PRAAx] J_new ≐ J_old + sum_h * log_G) :
    Γ ⊢[PRAAx]
      monus sum_h zero * log_G ≐ sum_h * log_G ⋏
      monus J_new (J_old + monus sum_h zero * log_G) ≐ zero := by
  have hb : Γ ⊢[PRAAx] monus sum_h zero * log_G ≐ sum_h * log_G :=
    congrMul (monus_zero sum_h) (.eqRefl log_G)
  exact .andI hb (le_congr h.eqSymm (congrAdd (.eqRefl J_old) hb.eqSymm) (le_refl _))

/-- Monotone profile-change bound (`main.tex` §6.2, Theorem `t:read` item 3):
if `inc_g ≤ inc_f + (g ∸ f) * log_G`, then `inc_g ∸ inc_f ≤ (g ∸ f) * log_G`. -/
theorem read_profile_monotone_gap {inc_f inc_g f g log_G : PTm n}
    (hstep : Γ ⊢[PRAAx] le inc_g (inc_f + monus g f * log_G)) :
    Γ ⊢[PRAAx] le (monus inc_g inc_f) (monus g f * log_G) :=
  reveal_label_upper_bound hstep

/-- Midpoint convexity for scaled read increments (`main.tex` §6.2, Theorem `t:read` item 4):
from `2 * J_mid ≤ J_1 + J_2` and linearity of the baseline `2 * B_mid = B_1 + B_2` with
`B_i ≤ J_i`, derive `2 * (J_mid ∸ B_mid) ≤ (J_1 ∸ B_1) + (J_2 ∸ B_2)`. -/
theorem read_joint_two_scale_convexity {J_mid J1 J2 B_mid B1 B2 : PTm n}
    (hJ : Γ ⊢[PRAAx] le (num 2 * J_mid) (J1 + J2))
    (hB : Γ ⊢[PRAAx] num 2 * B_mid ≐ B1 + B2)
    (h1 : Γ ⊢[PRAAx] le B1 J1)
    (h2 : Γ ⊢[PRAAx] le B2 J2) :
    Γ ⊢[PRAAx] le (num 2 * monus J_mid B_mid) (monus J1 B1 + monus J2 B2) := by
  refine .orE (le_total J_mid B_mid) ?_ ?_
  · have hz : (le J_mid B_mid :: Γ) ⊢[PRAAx] monus J_mid B_mid ≐ zero := Prf.hyp0
    have hl : (le J_mid B_mid :: Γ) ⊢[PRAAx] num 2 * monus J_mid B_mid ≐ zero :=
      (congrMul (.eqRefl (num 2)) hz).eqTrans (mul_zero (num 2))
    exact le_congr hl.eqSymm (.eqRefl _) (zero_le _)
  · have hspM : (le B_mid J_mid :: Γ) ⊢[PRAAx]
        J_mid ≐ B_mid + monus J_mid B_mid := eq_add_of_le Prf.hyp0
    have hsp1 : (le B_mid J_mid :: Γ) ⊢[PRAAx] J1 ≐ B1 + monus J1 B1 := eq_add_of_le h1.wk
    have hsp2 : (le B_mid J_mid :: Γ) ⊢[PRAAx] J2 ≐ B2 + monus J2 B2 := eq_add_of_le h2.wk
    have hl : (le B_mid J_mid :: Γ) ⊢[PRAAx]
        num 2 * J_mid ≐ num 2 * monus J_mid B_mid + (B1 + B2) := by
      have ha := congrMul (.eqRefl (num 2)) hspM
      have hr : (le B_mid J_mid :: Γ) ⊢[PRAAx]
          num 2 * (B_mid + monus J_mid B_mid)
            ≐ num 2 * monus J_mid B_mid + num 2 * B_mid := by ipra_ring
      exact ha.eqTrans (hr.eqTrans (congrAdd (.eqRefl _) hB.wk))
    have hr : (le B_mid J_mid :: Γ) ⊢[PRAAx]
        J1 + J2 ≐ (monus J1 B1 + monus J2 B2) + (B1 + B2) := by
      have ha := congrAdd hsp1 hsp2
      have hring : (le B_mid J_mid :: Γ) ⊢[PRAAx]
          (B1 + monus J1 B1) + (B2 + monus J2 B2)
            ≐ (monus J1 B1 + monus J2 B2) + (B1 + B2) := by ipra_ring
      exact ha.eqTrans hring
    exact le_of_add_le_add_right (c := B1 + B2) (le_congr hl hr hJ.wk)

/-- Exact integrand identity for reading an independent diagonal (`main.tex` §6.2,
Corollary `t:diagonalread`): `f ∸ min(f, h_U) = f ∸ h_U`. -/
theorem diagonal_read_exact_increment (f h_U : PTm n) :
    Γ ⊢[PRAAx] monus f (meet f h_U) ≐ monus f h_U := by
  refine .orE (le_total f h_U) ?_ ?_
  · have hm : (le f h_U :: Γ) ⊢[PRAAx] meet f h_U ≐ f := meet_left Prf.hyp0
    have hl : (le f h_U :: Γ) ⊢[PRAAx] monus f (meet f h_U) ≐ zero :=
      (congrMonus (.eqRefl f) hm).eqTrans (le_refl f)
    have hr : (le f h_U :: Γ) ⊢[PRAAx] monus f h_U ≐ zero := Prf.hyp0
    exact hl.eqTrans hr.eqSymm
  · exact congrMonus (.eqRefl f) (meet_right Prf.hyp0)

/-- Reading a fresh independent label at the origin (`h_U = 0`) gives full increment `f`
(`main.tex` §6.2, after Corollary `t:diagonalread`). -/
theorem diagonal_read_fresh_origin_exact (f : PTm n) :
    Γ ⊢[PRAAx] monus f (meet f zero) ≐ f :=
  (diagonal_read_exact_increment f zero).eqTrans (monus_zero f)

/-- Reading an independent label already covered by `h_U` (`f ≤ h_U`) gives increment `0`
(`main.tex` §6.2, Corollary `t:diagonalread`). -/
theorem diagonal_read_covered_zero {f h_U : PTm n}
    (hcov : Γ ⊢[PRAAx] le f h_U) :
    Γ ⊢[PRAAx] monus f (meet f h_U) ≐ zero :=
  (diagonal_read_exact_increment f h_U).eqTrans hcov

-- ============================================================================
-- Section 3: Marginal increment & knowledge rules
-- ============================================================================

/-- Marginal increment bound (`main.tex` §6.3, Lemma `t:marginal`):
from `J(A₁) + J(F₀) ≤ J(A₀) + J(F₁)` and `J(F₀) ≤ J(F₁)`, derive
`J(A₁) ∸ J(A₀) ≤ J(F₁) ∸ J(F₀)`. -/
theorem marginal_increment_free_bound {J_A0 J_A1 J_F0 J_F1 : PTm n}
    (hcmp : Γ ⊢[PRAAx] le (J_A1 + J_F0) (J_A0 + J_F1))
    (hF : Γ ⊢[PRAAx] le J_F0 J_F1) :
    Γ ⊢[PRAAx] le (monus J_A1 J_A0) (monus J_F1 J_F0) := by
  refine .orE (le_total J_A1 J_A0) ?_ ?_
  · have hz : (le J_A1 J_A0 :: Γ) ⊢[PRAAx] monus J_A1 J_A0 ≐ zero := Prf.hyp0
    exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · have hspA : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
        J_A1 ≐ J_A0 + monus J_A1 J_A0 := eq_add_of_le Prf.hyp0
    have hspF : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
        J_F1 ≐ J_F0 + monus J_F1 J_F0 := eq_add_of_le hF.wk
    have hl : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
        J_A1 + J_F0 ≐ monus J_A1 J_A0 + (J_A0 + J_F0) := by
      have ha := congrAdd hspA (.eqRefl J_F0)
      have hr : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
          (J_A0 + monus J_A1 J_A0) + J_F0
            ≐ monus J_A1 J_A0 + (J_A0 + J_F0) := by ipra_ring
      exact ha.eqTrans hr
    have hr : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
        J_A0 + J_F1 ≐ monus J_F1 J_F0 + (J_A0 + J_F0) := by
      have ha := congrAdd (.eqRefl J_A0) hspF
      have hring : (le J_A0 J_A1 :: Γ) ⊢[PRAAx]
          J_A0 + (J_F0 + monus J_F1 J_F0)
            ≐ monus J_F1 J_F0 + (J_A0 + J_F0) := by ipra_ring
      exact ha.eqTrans hring
    exact le_of_add_le_add_right (c := J_A0 + J_F0) (le_congr hl hr hcmp.wk)

/-- Knowledge rule for sums (`main.tex` §6.4, Theorem `t:knowledge` item 2):
`min(f, g)` is bounded by both input profiles and dominates any common lower bound. -/
theorem knowledge_sum_rule_meet {m f g : PTm n}
    (hf : Γ ⊢[PRAAx] le m f) (hg : Γ ⊢[PRAAx] le m g) :
    Γ ⊢[PRAAx] le m (meet f g) ⋏ le (meet f g) f ⋏ le (meet f g) g :=
  .andI (le_meet_local hf hg) (.andI (meet_le_left f g) (meet_le_right f g))

/-- Knowledge rule for alternative derivations (`main.tex` §6.4, Theorem `t:knowledge`
item 4): `max(f, g)` dominates both profiles and is bounded by any common upper bound. -/
theorem knowledge_alt_rule_join {f g u : PTm n}
    (hf : Γ ⊢[PRAAx] le f u) (hg : Γ ⊢[PRAAx] le g u) :
    Γ ⊢[PRAAx] le f (join f g) ⋏ le g (join f g) ⋏ le (join f g) u :=
  .andI (le_join_left f g) (.andI (le_join_right f g) (join_le hf hg))

/-- Monotonicity of zero-increment readability (`main.tex` §6.4, Theorem `t:knowledge`
item 4): if `inc_g ≤ inc_f` and `inc_f = 0`, then `inc_g = 0`. -/
theorem knowledge_monotone_decrease {inc_g inc_f : PTm n}
    (hmono : Γ ⊢[PRAAx] le inc_g inc_f)
    (hzero : Γ ⊢[PRAAx] inc_f ≐ zero) :
    Γ ⊢[PRAAx] inc_g ≐ zero :=
  le_antisymm (le_congr (.eqRefl inc_g) hzero hmono) (zero_le inc_g)

/-- Order-swap proof that a derived read is free (`main.tex` §6.4, proof of
Theorem `t:knowledge`): if `J_0 = J_I = J_IC` and `J_0 ≤ J_C ≤ J_IC`, then `J_C = J_0`
and `J_C ∸ J_0 = 0`. -/
theorem knowledge_order_swap_free {J0 J_I J_C J_IC : PTm n}
    (hI : Γ ⊢[PRAAx] J_I ≐ J0)
    (hIC : Γ ⊢[PRAAx] J_IC ≐ J_I)
    (hlo : Γ ⊢[PRAAx] le J0 J_C)
    (hhi : Γ ⊢[PRAAx] le J_C J_IC) :
    Γ ⊢[PRAAx] J_C ≐ J0 ⋏ monus J_C J0 ≐ zero := by
  have heq : Γ ⊢[PRAAx] J_C ≐ J0 :=
    le_antisymm (le_congr (.eqRefl J_C) (hIC.eqTrans hI) hhi) hlo
  exact .andI heq (le_congr heq.eqSymm (.eqRefl J0) (le_refl J0))

end LeanProofs.IPRA.Algebra.FiniteAlgebra.FiniteValueReadsAndKnowledgeRules
