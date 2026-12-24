import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement

/-!
# Controlled Permutation Reflection, Twist Functional, and Mirror Bound

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 14 (`Reflection by a controlled permutation`, `main.tex` lines 7845–8624):

1. **Section 1 — Controlled Vectors & CAT(0) Squared-Distance Inequalities (`t:capacity`)**:
   - `controlled_vector_normalized_lower`: cleared-denominator lower bound for
     `J(X) - W(S) log m ≥ ((1 - ε) log d)`.
   - `cat0_squared_distance_lower`: from the CAT(0) squared-distance inequality
     `(1 - t) ρ(O)² + t ρ(a)² ≥ ρ_m² + t(1 - t)` with `ρ_m ≥ ρ(O)` and `0 < t ≤ 1`,
     derive `ρ(a)² ≥ ρ(O)² + (1 - t)` (cleared denominator).
   - `capacity_free_extension_sandwiched`: collapsing the chain
     `W(C|A,B) = W(C|A,B,S) = W(C|A,B,S,Z) ≤ W(C|A,B,Z) ≤ W(C|A,B)` forces
     `W(Z|A,B) = W(Z|A,B,C) ≤ W(Z|A,C)` via the joint increment identity.

2. **Section 2 — Permutation Twist Functional `t_n(U)` (`t:twist`)**:
   - `reveal_sum_lower_bound`: revealing a summand label across `R ⊇ S` gives
     `p + W(S) log m ≤ J_init`.
   - `twist_single_page_exact`: a single-page factor contributes exactly `n * J(X)` to `t_n(U)`.
   - `twist_list_concat_le_full`: concatenating all `n!` left translates of a length-`l` list
     bounds the list-normalized twist by `t_n(U)`.
   - `twist_superadditive`: block-preserving permutations yield `t_k + t_l ≤ t_{k+l}` when
     `log(k!) + log(l!) ≤ log((k+l)!)` and `J_k + J_l ≤ J_{k+l}`.
   - `twist_tensor_subadditive`: grouping pairs by `σ = π₂ π₁⁻¹` yields
     `t_n(U₁ ⊗ U₂) ≤ t_n(U₁) + t_n(U₂)`.

3. **Section 3 — Wire Witness & Block Dimension (`t:wire`)**:
   - `wire_block_dimension_ge_succ`: for `D ≥ 2` and every `b`, `b + 1 ≤ D^b`.
   - `wire_block_dimension_growth`: `D ≥ 2` and `2 d ≤ D^b` give `2 (d * D) ≤ D^{b+1}`.
   - `wire_type_count_step`: `(l + 1) * (l + 1)^m = (l + 1)^{m+1}` for sequence type counts.
   - `wire_normalized_value_exact`: sandwiching `t(E_D)` by `2 log D` from both sides forces
     equality.

4. **Section 4 — Two-Page Unfolding, Reflection, and Mirror Bound (`t:unfold`, `t:reflected`,
   `t:mirrorbound`, `t:cross`)**:
   - `unfold_distance_gap_vanishes`: an upper bound `d ≤ 2 λ_F` with saturated integral
     `2 ∑ λ_F ≤ ∑ d` forces the total gap `∑(2 λ_F ∸ d)` to vanish.
   - `reflected_diagonal_half_perimeter_identity`: cutting the convex hull along the axis
     gives `W(A ∪ E) + W(B' ∪ E) = W(A ∪ B') + W(E)` from `P(A ∪ E) + P(B' ∪ E) = P(A ∪ B') + 2 W(E)`.
   - `example_triangle_mirror_increment`: for `A = {O, V}`, `B = {V}` with `V = (-1, 1)`,
     `V' = (-1, -1)`, `(√2 + 1) ∸ √2 = 1`.
   - `mirror_cross_submodularity_lower`: eq. `(t:cross)`,
     `W(D_* | K₁) ∸ W(D_* | K₀, V) ≤ W(V | K₁)`.
   - `mirror_integrand_strip_identity`: on the active strip `s < r_neg ≤ T s`,
     `((T - 1) s) ∸ ((T - 1) s ∸ (r_neg - s)) = r_neg - s`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.ControlledPermutationReflectionAndTwist

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monus_zero_eq_of_add_le {a b d : PTm n}
    (h1 : Γ ⊢[PRAAx] a + d ≐ b)
    (h2 : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] d ≐ zero := by
  have h3 : Γ ⊢[PRAAx] le (a + d) (a + zero) :=
    le_congr h1.eqSymm (add_zero a).eqSymm h2
  have h4 : Γ ⊢[PRAAx] le d zero :=
    le_of_add_le_add_right (c := a)
      (le_congr (add_comm a d) (add_comm a zero) h3)
  exact le_antisymm h4 (zero_le d)

-- ============================================================================
-- Section 1: Controlled vectors & CAT(0) squared-distance inequalities
-- ============================================================================

/-- Cleared-denominator lower bound for controlled vectors (`main.tex` §14.2,
Lemma `t:capacity`): from `W_S log_m + gain ≤ J_X` and `num_gain log_d ≤ gain * den`,
we get `W_S log_m * den + num_gain log_d ≤ J_X * den`. -/
theorem controlled_vector_normalized_lower {W_S log_m gain J_X num_gain log_d den : PTm n}
    (hJ : Γ ⊢[PRAAx] le (W_S * log_m + gain) J_X)
    (hgain : Γ ⊢[PRAAx] le (num_gain * log_d) (gain * den)) :
    Γ ⊢[PRAAx] le (W_S * log_m * den + num_gain * log_d) (J_X * den) := by
  have h1 : Γ ⊢[PRAAx]
      le (W_S * log_m * den + num_gain * log_d) (W_S * log_m * den + gain * den) :=
    add_le_add_left (W_S * log_m * den) hgain
  have hdist : Γ ⊢[PRAAx]
      W_S * log_m * den + gain * den ≐ (W_S * log_m + gain) * den := by ipra_ring
  have h2 : Γ ⊢[PRAAx] le ((W_S * log_m + gain) * den) (J_X * den) :=
    mul_le_mul_right den hJ
  exact le_trans (le_congr (.eqRefl _) hdist h1) h2

/-- Cleared-denominator CAT(0) squared-distance inequality (`main.tex` §14.2, proof of
Lemma `t:capacity`): if `t_num > 0`, `t_num ≤ t_den`, `ρ_O ≤ ρ_m`, and
`t_den² * ρ_m² + t_num * (t_den ∸ t_num) ≤ t_den * (t_den ∸ t_num) * ρ_O² + t_num * t_den * ρ_a²`,
then `t_den * ρ_O² + (t_den ∸ t_num) ≤ t_den * ρ_a²`. -/
theorem cat0_squared_distance_lower {t_num t_den rhoO rhoA rhoM : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero t_num)
    (ht : Γ ⊢[PRAAx] le t_num t_den)
    (hmono : Γ ⊢[PRAAx] le rhoO rhoM)
    (hcat : Γ ⊢[PRAAx]
      le (t_den * t_den * (rhoM * rhoM) + t_num * monus t_den t_num)
         (t_den * monus t_den t_num * (rhoO * rhoO) + t_num * t_den * (rhoA * rhoA))) :
    Γ ⊢[PRAAx] le (t_den * (rhoO * rhoO) + monus t_den t_num) (t_den * (rhoA * rhoA)) := by
  let rem_t : PTm n := monus t_den t_num
  have hsplit : Γ ⊢[PRAAx] t_den ≐ t_num + rem_t := eq_add_of_le ht
  have hsq : Γ ⊢[PRAAx] le (rhoO * rhoO) (rhoM * rhoM) :=
    le_trans (mul_le_mul_left rhoO hmono) (mul_le_mul_right rhoM hmono)
  have hlhs1 : Γ ⊢[PRAAx]
      le (t_den * t_den * (rhoO * rhoO) + t_num * rem_t)
         (t_den * t_den * (rhoM * rhoM) + t_num * rem_t) :=
    add_le_add_right (t_num * rem_t) (mul_le_mul_left (t_den * t_den) hsq)
  have hchain : Γ ⊢[PRAAx]
      le (t_den * t_den * (rhoO * rhoO) + t_num * rem_t)
         (t_den * rem_t * (rhoO * rhoO) + t_num * t_den * (rhoA * rhoA)) :=
    le_trans hlhs1 hcat
  have hdecomp : Γ ⊢[PRAAx]
      t_den * t_den * (rhoO * rhoO)
        ≐ (t_num * t_den * (rhoO * rhoO)) + (t_den * rem_t * (rhoO * rhoO)) := by
    have h1 := congrMul (congrMul hsplit (.eqRefl t_den)) (.eqRefl (rhoO * rhoO))
    have h2 : Γ ⊢[PRAAx]
        (t_num + rem_t) * t_den * (rhoO * rhoO)
          ≐ (t_num * t_den * (rhoO * rhoO)) + (t_den * rem_t * (rhoO * rhoO)) := by ipra_ring
    exact h1.eqTrans h2
  have hlhs2 : Γ ⊢[PRAAx]
      t_den * t_den * (rhoO * rhoO) + t_num * rem_t
        ≐ (t_num * (t_den * (rhoO * rhoO) + rem_t)) + (t_den * rem_t * (rhoO * rhoO)) := by
    have hrearr : Γ ⊢[PRAAx]
        ((t_num * t_den * (rhoO * rhoO)) + (t_den * rem_t * (rhoO * rhoO))) + t_num * rem_t
          ≐ (t_num * (t_den * (rhoO * rhoO) + rem_t)) + (t_den * rem_t * (rhoO * rhoO)) := by
      ipra_ring
    exact (congrAdd hdecomp (.eqRefl (t_num * rem_t))).eqTrans hrearr
  have hrhs2 : Γ ⊢[PRAAx]
      t_den * rem_t * (rhoO * rhoO) + t_num * t_den * (rhoA * rhoA)
        ≐ t_num * (t_den * (rhoA * rhoA)) + (t_den * rem_t * (rhoO * rhoO)) := by ipra_ring
  have hcancel_add : Γ ⊢[PRAAx]
      le (t_num * (t_den * (rhoO * rhoO) + rem_t)) (t_num * (t_den * (rhoA * rhoA))) :=
    le_of_add_le_add_right (c := t_den * rem_t * (rhoO * rhoO))
      (le_congr hlhs2 hrhs2 hchain)
  exact mul_le_cancel_at (Common.pos_of_one_le hpos) hcancel_add

/-- Sandwiched extension step (`main.tex` §14.2, proof of Lemma `t:capacity`):
when `W(C|A,B) ≤ W(C|A,B,Z) ≤ W(C|A,B)`, the joint increment identity
`W(C|A,B) + W(Z|A,B,C) = W(Z|A,B) + W(C|A,B,Z)` forces `W(Z|A,B,C) = W(Z|A,B)`,
and submodularity `W(Z|A,B,C) ≤ W(Z|A,C)` gives `W(Z|A,B) ≤ W(Z|A,C)`. -/
theorem capacity_free_extension_sandwiched
    {W_C_AB W_C_ABZ W_Z_AB W_Z_ABC W_Z_AC : PTm n}
    (hle1 : Γ ⊢[PRAAx] le W_C_AB W_C_ABZ)
    (hle2 : Γ ⊢[PRAAx] le W_C_ABZ W_C_AB)
    (hjoint : Γ ⊢[PRAAx] W_C_AB + W_Z_ABC ≐ W_Z_AB + W_C_ABZ)
    (hsub : Γ ⊢[PRAAx] le W_Z_ABC W_Z_AC) :
    Γ ⊢[PRAAx] W_Z_AB ≐ W_Z_ABC ⋏ le W_Z_AB W_Z_AC := by
  have heqC : Γ ⊢[PRAAx] W_C_AB ≐ W_C_ABZ := le_antisymm hle1 hle2
  have h1 : Γ ⊢[PRAAx] W_Z_ABC + W_C_AB ≐ W_Z_AB + W_C_AB :=
    (add_comm W_Z_ABC W_C_AB).eqTrans
      (hjoint.eqTrans (congrAdd (.eqRefl W_Z_AB) heqC.eqSymm))
  have hle_a : Γ ⊢[PRAAx] le W_Z_AB W_Z_ABC :=
    le_of_add_le_add_right (c := W_C_AB) (le_congr h1 (.eqRefl _) (le_refl _))
  have hle_b : Γ ⊢[PRAAx] le W_Z_ABC W_Z_AB :=
    le_of_add_le_add_right (c := W_C_AB) (le_congr h1.eqSymm (.eqRefl _) (le_refl _))
  have heqZ : Γ ⊢[PRAAx] W_Z_AB ≐ W_Z_ABC := le_antisymm hle_a hle_b
  exact .andI heqZ (le_congr heqZ.eqSymm (.eqRefl _) hsub)

-- ============================================================================
-- Section 2: Permutation twist functional t_n(U)
-- ============================================================================

/-- Label-reveal sum estimate (`main.tex` §14.3, proof of Lemma `t:twist`):
if `p + (W_S + dW) log_m ≤ J_full` and `J_full ≤ J_init + dW log_m`, then
`p + W_S log_m ≤ J_init`. -/
theorem reveal_sum_lower_bound {p W_S dW log_m J_full J_init : PTm n}
    (hfull : Γ ⊢[PRAAx] le (p + (W_S + dW) * log_m) J_full)
    (hrev : Γ ⊢[PRAAx] le J_full (J_init + dW * log_m)) :
    Γ ⊢[PRAAx] le (p + W_S * log_m) J_init := by
  have hchain : Γ ⊢[PRAAx] le (p + (W_S + dW) * log_m) (J_init + dW * log_m) :=
    le_trans hfull hrev
  have hrearr : Γ ⊢[PRAAx]
      p + (W_S + dW) * log_m ≐ (p + W_S * log_m) + dW * log_m := by ipra_ring
  exact le_of_add_le_add_right (c := dW * log_m) (le_congr hrearr (.eqRefl _) hchain)

/-- Single-page twist exactness (`main.tex` §14.3, Lemma `t:twist`):
for a factor contributing `n_lanes * J_X + W_S * log_fact`, subtracting `W_S * log_fact`
gives exactly `n_lanes * J_X`. -/
theorem twist_single_page_exact (n_lanes J_X W_S log_fact : PTm n) :
    Γ ⊢[PRAAx] monus (n_lanes * J_X + W_S * log_fact) (W_S * log_fact) ≐ n_lanes * J_X :=
  add_monus (n_lanes * J_X) (W_S * log_fact)

/-- Permutation-list comparison (`main.tex` §14.3, proof of Lemma `t:twist`):
concatenating all `n!` left translates of a length-`l` list yields
`J_list + W_S * log_fact ≤ J_full + W_S * log_l`. -/
theorem twist_list_concat_le_full {J_list J_concat J_full W_S log_fact log_l : PTm n}
    (hconcat : Γ ⊢[PRAAx] le (J_list + W_S * log_fact) J_concat)
    (hmult : Γ ⊢[PRAAx] J_concat ≐ J_full + W_S * log_l) :
    Γ ⊢[PRAAx] le (J_list + W_S * log_fact) (J_full + W_S * log_l) :=
  le_congr (.eqRefl _) hmult hconcat

/-- Superadditivity of the permutation twist `t_n(U) = J_n ∸ W_S * log(n!)`
(`main.tex` §14.3, Lemma `t:twist`): from block-preserving permutations giving
`J_k + J_l ≤ J_kl` and `W_S * (log_k + log_l) ≤ W_S * log_kl` with the exact
comparison `J_k + J_l + W_S * log_kl ≤ J_kl + W_S * (log_k + log_l)` (i.e., from
the list comparison against the `k! l!` block-preserving list), we get
`t_k + t_l ≤ t_kl`. -/
theorem twist_superadditive {J_k J_l J_kl W_S log_k log_l log_kl : PTm n}
    (hbk : Γ ⊢[PRAAx] le (W_S * log_k) J_k)
    (hbl : Γ ⊢[PRAAx] le (W_S * log_l) J_l)
    (hcmp : Γ ⊢[PRAAx] le (J_k + J_l + W_S * log_kl) (J_kl + W_S * (log_k + log_l))) :
    Γ ⊢[PRAAx]
      le (monus J_k (W_S * log_k) + monus J_l (W_S * log_l))
         (monus J_kl (W_S * log_kl)) := by
  let t_k : PTm n := monus J_k (W_S * log_k)
  let t_l : PTm n := monus J_l (W_S * log_l)
  have hsk : Γ ⊢[PRAAx] J_k ≐ W_S * log_k + t_k := eq_add_of_le hbk
  have hsl : Γ ⊢[PRAAx] J_l ≐ W_S * log_l + t_l := eq_add_of_le hbl
  have h1 : Γ ⊢[PRAAx]
      le ((t_k + t_l + W_S * log_kl) + W_S * (log_k + log_l))
         (J_kl + W_S * (log_k + log_l)) := by
    have hrearr : Γ ⊢[PRAAx]
        J_k + J_l + W_S * log_kl
          ≐ (t_k + t_l + W_S * log_kl) + W_S * (log_k + log_l) := by
      have hsub := congrAdd (congrAdd hsk hsl) (.eqRefl (W_S * log_kl))
      have hring : Γ ⊢[PRAAx]
          (W_S * log_k + t_k) + (W_S * log_l + t_l) + W_S * log_kl
            ≐ (t_k + t_l + W_S * log_kl) + W_S * (log_k + log_l) := by ipra_ring
      exact hsub.eqTrans hring
    exact le_congr hrearr (.eqRefl _) hcmp
  have h2 : Γ ⊢[PRAAx] le (t_k + t_l + W_S * log_kl) J_kl :=
    le_of_add_le_add_right (c := W_S * (log_k + log_l)) h1
  have hbkl : Γ ⊢[PRAAx] le (W_S * log_kl) J_kl :=
    le_trans (le_add_left (W_S * log_kl) (t_k + t_l)) h2
  have h3 : Γ ⊢[PRAAx]
      le ((t_k + t_l) + W_S * log_kl) (monus J_kl (W_S * log_kl) + W_S * log_kl) :=
    le_congr (.eqRefl _) ((eq_add_of_le hbkl).eqTrans (add_comm _ _)) h2
  exact le_of_add_le_add_right (c := W_S * log_kl) h3

/-- Tensor subadditivity of the permutation twist (`main.tex` §14.3, Lemma `t:twist`):
grouping `(n!)²` pairs `(π₁, π₂)` by `σ = π₂ π₁⁻¹` yields
`t_n(U₁ ⊗ U₂) ≤ t_n(U₁) + t_n(U₂)`. -/
theorem twist_tensor_subadditive {J_prod J1 J2 W_S log_fact : PTm n}
    (hb1 : Γ ⊢[PRAAx] le (W_S * log_fact) J1)
    (hb2 : Γ ⊢[PRAAx] le (W_S * log_fact) J2)
    (hgrp : Γ ⊢[PRAAx] le (J_prod + W_S * log_fact) (J1 + J2)) :
    Γ ⊢[PRAAx]
      le (monus J_prod (W_S * log_fact))
         (monus J1 (W_S * log_fact) + monus J2 (W_S * log_fact)) := by
  let t1 : PTm n := monus J1 (W_S * log_fact)
  let t2 : PTm n := monus J2 (W_S * log_fact)
  have hs1 : Γ ⊢[PRAAx] J1 ≐ W_S * log_fact + t1 := eq_add_of_le hb1
  have hs2 : Γ ⊢[PRAAx] J2 ≐ W_S * log_fact + t2 := eq_add_of_le hb2
  have hrhs : Γ ⊢[PRAAx]
      J1 + J2 ≐ (t1 + t2 + W_S * log_fact) + W_S * log_fact := by
    have hring : Γ ⊢[PRAAx]
        (W_S * log_fact + t1) + (W_S * log_fact + t2)
          ≐ (t1 + t2 + W_S * log_fact) + W_S * log_fact := by ipra_ring
    exact (congrAdd hs1 hs2).eqTrans hring
  have h1 : Γ ⊢[PRAAx] le J_prod (t1 + t2 + W_S * log_fact) :=
    le_of_add_le_add_right (c := W_S * log_fact) (le_congr (.eqRefl _) hrhs hgrp)
  refine .orE (le_total J_prod (W_S * log_fact)) ?_ ?_
  · have hz : (le J_prod (W_S * log_fact) :: Γ) ⊢[PRAAx]
        monus J_prod (W_S * log_fact) ≐ zero := Prf.hyp0
    exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · have hsp : (le (W_S * log_fact) J_prod :: Γ) ⊢[PRAAx]
        J_prod ≐ monus J_prod (W_S * log_fact) + W_S * log_fact :=
      (eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _)
    exact le_of_add_le_add_right (c := W_S * log_fact)
      (le_congr hsp (.eqRefl _) h1.wk)

-- ============================================================================
-- Section 3: Wire witness & block dimension
-- ============================================================================

private abbrev wireBlockGeSuccF : Fm PTm 2 :=
  le (num 2) (var 1) ⟶ le (succ (var 0)) (pw (var 1) (var 0))

private theorem wire_block_ge_succ₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] wireBlockGeSuccF := by
  refine ind _ ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [wireBlockGeSuccF, Fm.subst_imp, le, PTm.subst_monus, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, PTm.subst_num, subst_ap2, Syn.subst_var,
      Syn.inst, Fm.subst_eq]
    exact .impI (le_congr (.eqRefl one) (pw_zero (var 0)).eqSymm (le_refl one))
  · simp only [wireBlockGeSuccF, Fm.subst_imp, le, PTm.subst_monus, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, PTm.subst_num, subst_ap2, Syn.subst_var,
      Fm.subst_eq]
    refine .impI ?_
    have hD : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx] le (num 2) (var 1) :=
      Prf.hyp0
    have ih : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx]
        le (succ (var 0)) (pw (var 1) (var 0)) :=
      .impE Prf.hyp1 Prf.hyp0
    have h1 : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx]
        le (succ (var 0) * num 2) (pw (var 1) (var 0) * var 1) :=
      le_trans (mul_le_mul_left (succ (var 0)) hD) (mul_le_mul_right (var 1) ih)
    have h2 : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx]
        le (succ (succ (var 0))) (succ (var 0) * num 2) := by
      have heq : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx]
          succ (var 0) * num 2 ≐ succ (succ (var 0)) + var 0 := by ipra_ring
      exact le_congr (.eqRefl _) heq.eqSymm (le_add_right _ (var 0))
    have hpw : (le (num 2) (var 1) :: [wireBlockGeSuccF]) ⊢[PRAAx]
        pw (var 1) (succ (var 0)) ≐ pw (var 1) (var 0) * var 1 :=
      pw_succ (var 1) (var 0)
    exact le_congr (.eqRefl _) hpw.eqSymm (le_trans h2 h1)

/-- Exponential domination for wire-block grouping (`main.tex` §14.3.1, Lemma `t:wire`):
for any base `D ≥ 2` and exponent `b`, `b + 1 ≤ D^b`. -/
theorem wire_block_dimension_ge_succ {D : PTm n} (b : PTm n)
    (hD : Γ ⊢[PRAAx] le (num 2) D) :
    Γ ⊢[PRAAx] le (succ b) (pw D b) := by
  have h := inst (Γ := Γ) wire_block_ge_succ₀ (![b, D] : Fin 2 → PTm n)
  have h' : Γ ⊢[PRAAx] le (num 2) D ⟶ le (succ b) (pw D b) := by
    simpa [wireBlockGeSuccF, Fm.subst_imp, le, PTm.subst_monus, PTm.subst_succ,
      PTm.subst_num, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fm.subst_eq] using h
  exact .impE h' hD

/-- One block-grouping step (`main.tex` §14.3.1, Lemma `t:wire`):
if `2 d ≤ D^b`, then `2 (d * D) ≤ D^{b+1}`. -/
theorem wire_block_dimension_growth {D d b : PTm n}
    (hL : Γ ⊢[PRAAx] le (num 2 * d) (pw D b)) :
    Γ ⊢[PRAAx] le (num 2 * (d * D)) (pw D (succ b)) := by
  have hmul : Γ ⊢[PRAAx] le ((num 2 * d) * D) (pw D b * D) :=
    mul_le_mul_right D hL
  have hl : Γ ⊢[PRAAx] (num 2 * d) * D ≐ num 2 * (d * D) := by ipra_ring
  have hr : Γ ⊢[PRAAx] pw D b * D ≐ pw D (succ b) := (pw_succ D b).eqSymm
  exact le_congr hl hr hmul

/-- Type-count bound recurrence `(l + 1) * (l + 1)^m = (l + 1)^{m+1}` (`main.tex` §14.3.1,
proof of Lemma `t:wire`). -/
theorem wire_type_count_step (l m : PTm n) :
    Γ ⊢[PRAAx] succ l * pw (succ l) m ≐ pw (succ l) (succ m) :=
  (mul_comm (succ l) (pw (succ l) m)).eqTrans (pw_succ (succ l) m).eqSymm

/-- Exact wire value from matching upper and lower bounds (`main.tex` §14.3.1,
Lemma `t:wire`). -/
theorem wire_normalized_value_exact {t_E log_D : PTm n}
    (hup : Γ ⊢[PRAAx] le t_E (num 2 * log_D))
    (hlo : Γ ⊢[PRAAx] le (num 2 * log_D) t_E) :
    Γ ⊢[PRAAx] t_E ≐ num 2 * log_D :=
  le_antisymm hup hlo

-- ============================================================================
-- Section 4: Two-page unfolding, reflection, and mirror bound
-- ============================================================================

/-- Saturation of the unfolding distance integral (`main.tex` §14.4, Lemma `t:unfold`):
if `sum_d + sum_gap = 2 * sum_lam` and `2 * sum_lam ≤ sum_d`, then `sum_gap = 0`. -/
theorem unfold_distance_gap_vanishes {sum_d sum_gap sum_lam : PTm n}
    (hsum : Γ ⊢[PRAAx] sum_d + sum_gap ≐ num 2 * sum_lam)
    (hlo : Γ ⊢[PRAAx] le (num 2 * sum_lam) sum_d) :
    Γ ⊢[PRAAx] sum_gap ≐ zero :=
  monus_zero_eq_of_add_le hsum hlo

/-- Half-perimeter splitting identity for a reflected diagonal (`main.tex` §14.4,
Corollary `t:reflected`): from `P(A ∪ E) + P(B' ∪ E) = P(A ∪ B') + 2 W(E)` and
`P = 2 W`, cancelling `2` yields `W(A ∪ E) + W(B' ∪ E) = W(A ∪ B') + W(E)`. -/
theorem reflected_diagonal_half_perimeter_identity {W_AE W_BE W_AB W_E : PTm n}
    (hperim : Γ ⊢[PRAAx]
      num 2 * W_AE + num 2 * W_BE ≐ num 2 * W_AB + num 2 * W_E) :
    Γ ⊢[PRAAx] W_AE + W_BE ≐ W_AB + W_E := by
  have hfac : Γ ⊢[PRAAx]
      num 2 * (W_AE + W_BE) ≐ num 2 * (W_AB + W_E) := by
    have hl : Γ ⊢[PRAAx] num 2 * (W_AE + W_BE) ≐ num 2 * W_AE + num 2 * W_BE := by ipra_ring
    have hr : Γ ⊢[PRAAx] num 2 * W_AB + num 2 * W_E ≐ num 2 * (W_AB + W_E) := by ipra_ring
    exact hl.eqTrans (hperim.eqTrans hr)
  have h1 : Γ ⊢[PRAAx] le (W_AE + W_BE) (W_AB + W_E) :=
    mul_le_cancel (d' := one) (le_congr hfac.eqSymm (.eqRefl _) (le_refl _))
  have h2 : Γ ⊢[PRAAx] le (W_AB + W_E) (W_AE + W_BE) :=
    mul_le_cancel (d' := one) (le_congr hfac (.eqRefl _) (le_refl _))
  exact le_antisymm h1 h2

/-- Example triangle mirror increment (`main.tex` §14.4, after Corollary `t:reflected`):
`W({O, V, V'}) ∸ W({O, V}) = (s2 + 1) ∸ s2 = 1` for any `s2` representing `√2`. -/
theorem example_triangle_mirror_increment (s2 : PTm n) :
    Γ ⊢[PRAAx] monus (s2 + one) s2 ≐ one :=
  (congrMonus (add_comm s2 one) (.eqRefl s2)).eqTrans (add_monus one s2)

/-- Cross-submodularity bound of Theorem `t:mirrorbound` (`main.tex` §14.4, eq. `t:cross`):
from `W(D_* | K₁) ≤ W(D_* | K₁, V) + W(V | K₁)` and `W(D_* | K₁, V) ≤ W(D_* | K₀, V)`,
we obtain `W(D_* | K₁) ∸ W(D_* | K₀, V) ≤ W(V | K₁)`. -/
theorem mirror_cross_submodularity_lower
    {W_V_K1 W_D_K1 W_D_K1V W_D_K0V : PTm n}
    (hsub : Γ ⊢[PRAAx] le W_D_K1 (W_D_K1V + W_V_K1))
    (hmono : Γ ⊢[PRAAx] le W_D_K1V W_D_K0V) :
    Γ ⊢[PRAAx] le (monus W_D_K1 W_D_K0V) W_V_K1 := by
  have h1 : Γ ⊢[PRAAx] le W_D_K1 (W_D_K0V + W_V_K1) :=
    le_trans hsub (add_le_add_right W_V_K1 hmono)
  refine .orE (le_total W_D_K1 W_D_K0V) ?_ ?_
  · have hz : (le W_D_K1 W_D_K0V :: Γ) ⊢[PRAAx] monus W_D_K1 W_D_K0V ≐ zero := Prf.hyp0
    exact le_congr hz.eqSymm (.eqRefl _) (zero_le W_V_K1)
  · have hsp : (le W_D_K0V W_D_K1 :: Γ) ⊢[PRAAx]
        W_D_K1 ≐ monus W_D_K1 W_D_K0V + W_D_K0V :=
      (eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _)
    exact le_of_add_le_add_right (c := W_D_K0V)
      (le_congr hsp (add_comm W_D_K0V W_V_K1) h1.wk)

/-- Active-strip integrand identity of Theorem `t:mirrorbound` (`main.tex` §14.4,
lines 8605–8611): for `s ≤ r_neg ≤ T * s`, we have `r_neg ∸ s ≤ (T ∸ 1) * s`, so
`((T ∸ 1) * s) ∸ (((T ∸ 1) * s) ∸ (r_neg ∸ s)) = r_neg ∸ s`. -/
theorem mirror_integrand_strip_identity {T s r_neg : PTm n}
    (hT : Γ ⊢[PRAAx] le one T)
    (hhi : Γ ⊢[PRAAx] le r_neg (T * s)) :
    Γ ⊢[PRAAx]
      monus (monus T one * s) (monus (monus T one * s) (monus r_neg s))
        ≐ monus r_neg s := by
  let a : PTm n := monus T one * s
  let b : PTm n := monus r_neg s
  have hle : Γ ⊢[PRAAx] le b a := by
    have hsplit : Γ ⊢[PRAAx] T * s ≐ a + s := by
      have h1 := congrMul (eq_add_of_le hT) (.eqRefl s)
      have h2 : Γ ⊢[PRAAx] (one + monus T one) * s ≐ monus T one * s + s := by ipra_ring
      exact h1.eqTrans h2
    have hbound : Γ ⊢[PRAAx] le r_neg (a + s) := le_congr (.eqRefl _) hsplit hhi
    refine .orE (le_total r_neg s) ?_ ?_
    · have hz : (le r_neg s :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
      exact le_congr hz.eqSymm (.eqRefl _) (zero_le a)
    · have hsp : (le s r_neg :: Γ) ⊢[PRAAx] r_neg ≐ b + s :=
        (eq_add_of_le Prf.hyp0).eqTrans (add_comm s b)
      exact le_of_add_le_add_right (c := s) (le_congr hsp (.eqRefl _) hbound.wk)
  have hsp_ab : Γ ⊢[PRAAx] a ≐ b + monus a b := eq_add_of_le hle
  exact (congrMonus hsp_ab (.eqRefl (monus a b))).eqTrans (add_monus b (monus a b))

end LeanProofs.IPRA.Algebra.FiniteAlgebra.ControlledPermutationReflectionAndTwist
