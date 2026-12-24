import IPRADerivations.Algebra.FiniteAlgebra.AngularDisplacementFactorization

/-!
# Lattice Split, Angular Fan Walls, and High-Seed Horizontal Fraction Bounds

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 13 (`Splitting an integer signal by direction`, `main.tex` lines
7541–7844, Lemma `\ref{a:split}`, Corollary `\ref{a:fan}`, and Definition `\ref{a:seed}`):

1. **Section 1 — Exact Two-Share Lattice Split & Convex-Hull Support Inclusion–Exclusion**:
   - `exact_lattice_split_partner`, `two_share_box_alphabet_bound`.
   - `join_comm`, `join_assoc`, `support_join_inclusion_exclusion` (`main.tex` eqs. (7646)–(7651)).

2. **Section 2 — Angular Fan-Wall Support & Short-Arc Overlap (`Corollary \ref{a:fan}`)**:
   - `fan_wall_off_sector_two_D0`, `fan_wall_off_sector_D0`.
   - `fan_wall_overlap_meet_eq`, `fan_wall_overlap_zero_outside_arc`, `fan_wall_overlap_cap`.

3. **Section 3 — High-Seed Momentum-Slope Weighted Average & Horizontal Fraction Sandwich**:
   - `seed_slope_weighted_average_identity` (`main.tex` eq. (7780)).
   - `seed_horizontal_fraction_lower`, `seed_horizontal_fraction_upper` (`main.tex` eq. (7816)).
   - `seed_anchor_share_lower` (bridges directly to `end_cell_H0_dominates_s_plus`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.LatticeSplitAndFanWalls

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
  (join join_left join_right le_join_left le_join_right join_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Exact Two-Share Lattice Split & Support Inclusion–Exclusion -/

/-- Exact reconstruction of a two-share split `x = x_A + (x ∸ x_A)` (`main.tex` eq. (7595)). -/
theorem exact_lattice_split_partner {x x_A : PTm n} (h : Γ ⊢[PRAAx] le x_A x) :
    Γ ⊢[PRAAx] x_A + monus x x_A ≐ x :=
  (eq_add_of_le h).eqSymm

/-- Alphabet bound for the partner share `x_B = (x + L) ∸ x_A ≤ X_max + L`
(`main.tex` line 7635). -/
theorem two_share_box_alphabet_bound {x X_max L x_A : PTm n}
    (hx : Γ ⊢[PRAAx] le x X_max) :
    Γ ⊢[PRAAx] le (monus (x + L) x_A) (X_max + L) :=
  le_trans (Common.monus_le_self (x + L) x_A) (add_le_add_right L hx)

/-- Commutativity of pointwise maximum `join`. -/
theorem join_comm (a b : PTm n) : Γ ⊢[PRAAx] join a b ≐ join b a :=
  .orE (le_total a b)
    ((join_right Prf.hyp0).eqTrans (join_left Prf.hyp0).eqSymm)
    ((join_left Prf.hyp0).eqTrans (join_right Prf.hyp0).eqSymm)

/-- Associativity of pointwise maximum `join`. -/
theorem join_assoc (a b c : PTm n) : Γ ⊢[PRAAx] join (join a b) c ≐ join a (join b c) :=
  le_antisymm
    (join_le
      (join_le (le_join_left a (join b c))
        (le_trans (le_join_left b c) (le_join_right a (join b c))))
      (le_trans (le_join_right b c) (le_join_right a (join b c))))
    (join_le
      (le_trans (le_join_left a b) (le_join_left (join a b) c))
      (join_le
        (le_trans (le_join_right a b) (le_join_left (join a b) c))
        (le_join_right (join a b) c)))

/-- **Convex-Hull Support Inclusion–Exclusion** (`main.tex` eqs. (7646)–(7651)):
`max(h_U, h_A) + max(h_U, h_B) = h_U + max(h_U, max(h_A, h_B)) + (min(h_A, h_B) ∸ h_U)`. -/
theorem support_join_inclusion_exclusion (h_U h_A h_B : PTm n) :
    Γ ⊢[PRAAx] join h_U h_A + join h_U h_B ≐
      h_U + join h_U (join h_A h_B) + monus (meet h_A h_B) h_U := by
  refine .orE (le_total h_A h_B) ?_ ?_
  · let Δ1 : List (Fm PTm n) := le h_A h_B :: Γ
    have h1 : Δ1 ⊢[PRAAx] le h_A h_B := Prf.hyp0
    have hR : Δ1 ⊢[PRAAx] h_U + join h_U (join h_A h_B) + monus (meet h_A h_B) h_U ≐
        h_U + join h_U h_B + monus h_A h_U :=
      congrAdd (congrAdd (.eqRefl h_U)
        (congrAdd (.eqRefl h_U) (congrMonus (join_right h1) (.eqRefl h_U))))
        (congrMonus (meet_left h1) (.eqRefl h_U))
    have hL : Δ1 ⊢[PRAAx] join h_U h_A + join h_U h_B ≐ h_U + join h_U h_B + monus h_A h_U := by
      change Δ1 ⊢[PRAAx] (h_U + monus h_A h_U) + join h_U h_B ≐ h_U + join h_U h_B + monus h_A h_U
      exact (add_assoc h_U (monus h_A h_U) (join h_U h_B)).eqTrans
        ((congrAdd (.eqRefl h_U) (add_comm (monus h_A h_U) (join h_U h_B))).eqTrans
          (add_assoc h_U (join h_U h_B) (monus h_A h_U)).eqSymm)
    exact hL.eqTrans hR.eqSymm
  · let Δ2 : List (Fm PTm n) := le h_B h_A :: Γ
    have h2 : Δ2 ⊢[PRAAx] le h_B h_A := Prf.hyp0
    have hR : Δ2 ⊢[PRAAx] h_U + join h_U (join h_A h_B) + monus (meet h_A h_B) h_U ≐
        h_U + join h_U h_A + monus h_B h_U :=
      congrAdd (congrAdd (.eqRefl h_U)
        (congrAdd (.eqRefl h_U) (congrMonus (join_left h2) (.eqRefl h_U))))
        (congrMonus (meet_right h2) (.eqRefl h_U))
    have hL : Δ2 ⊢[PRAAx] join h_U h_A + join h_U h_B ≐ h_U + join h_U h_A + monus h_B h_U := by
      change Δ2 ⊢[PRAAx] join h_U h_A + (h_U + monus h_B h_U) ≐ h_U + join h_U h_A + monus h_B h_U
      exact (add_assoc (join h_U h_A) h_U (monus h_B h_U)).eqSymm.eqTrans
        (congrAdd (add_comm (join h_U h_A) h_U) (.eqRefl (monus h_B h_U)))
    exact hL.eqTrans hR.eqSymm

/-! ## Section 2: Angular Fan-Wall Support & Short-Arc Overlap (`Corollary \ref{a:fan}`) -/

/-- Strong off-sector fan-wall bound: `2 D_0 ‖P‖ ≤ L |n·P| + 2 D_0 |t·P|` whenever
`2 D_0 ≤ L` and `‖P‖ ≤ |n·P| + |t·P|` (`main.tex` eq. (7698)). -/
theorem fan_wall_off_sector_two_D0 {D₀ L norm_P n_abs t_abs : PTm n}
    (hL : Γ ⊢[PRAAx] le (two * D₀) L)
    (hnorm : Γ ⊢[PRAAx] le norm_P (n_abs + t_abs)) :
    Γ ⊢[PRAAx] le (two * D₀ * norm_P) (L * n_abs + two * D₀ * t_abs) :=
  le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (two * D₀) hnorm))
    (add_le_add_right (two * D₀ * t_abs) (mul_le_mul_right n_abs hL))

/-- Off-sector fan-wall support bound `D_0 ‖P‖ ≤ L |n·P| + 2 D_0 |t·P|`
(`main.tex` eq. (7698)). -/
theorem fan_wall_off_sector_D0 {D₀ L norm_P n_abs t_abs : PTm n}
    (hL : Γ ⊢[PRAAx] le (two * D₀) L)
    (hnorm : Γ ⊢[PRAAx] le norm_P (n_abs + t_abs)) :
    Γ ⊢[PRAAx] le (D₀ * norm_P) (L * n_abs + two * D₀ * t_abs) :=
  le_trans
    (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] D₀ * norm_P + D₀ * norm_P ≐ two * D₀ * norm_P)
      (le_add_right (D₀ * norm_P) (D₀ * norm_P)))
    (fan_wall_off_sector_two_D0 hL hnorm)

/-- Pointwise overlap identity `min((2 D_0 |t·P| ∸ L |n·P|), L |n·P| + 2 D_0 |t·P|) = 2 D_0 |t·P| ∸ L |n·P|`
(`main.tex` eq. (7705)). -/
theorem fan_wall_overlap_meet_eq (D₀ L n_abs t_abs : PTm n) :
    Γ ⊢[PRAAx]
      meet (monus (two * D₀ * t_abs) (L * n_abs)) (L * n_abs + two * D₀ * t_abs) ≐
      monus (two * D₀ * t_abs) (L * n_abs) :=
  meet_left (le_trans (Common.monus_le_self _ _) (le_add_left _ _))

/-- Outside the two short arcs around the cut (`2 D_0 |t·P| ≤ L |n·P|`), the overlap vanishes. -/
theorem fan_wall_overlap_zero_outside_arc {D₀ L n_abs t_abs : PTm n}
    (h : Γ ⊢[PRAAx] le (two * D₀ * t_abs) (L * n_abs)) :
    Γ ⊢[PRAAx] monus (two * D₀ * t_abs) (L * n_abs) ≐ zero :=
  h

/-- On the unit circle (`|t·P| ≤ S`), the fan-wall overlap is bounded by `2 D_0 S`
(`main.tex` line 7709). -/
theorem fan_wall_overlap_cap {D₀ L n_abs t_abs S : PTm n}
    (ht : Γ ⊢[PRAAx] le t_abs S) :
    Γ ⊢[PRAAx] le (monus (two * D₀ * t_abs) (L * n_abs)) (two * D₀ * S) :=
  le_trans (Common.monus_le_self _ _) (mul_le_mul_left (two * D₀) ht)

/-! ## Section 3: High-Seed Momentum-Slope Weighted Average & Horizontal Fraction Sandwich -/

/-- Cleared weighted-average slope identity (`main.tex` eq. (7780)):
from `a_x ≤ a_w ≤ a_y`, `r_x = a_x s_x`, `r_y = a_y s_y`, and `r_x + r_y = a_w (s_x + s_y)`,
we obtain `(a_y - a_x) s_x = (a_y - a_w) (s_x + s_y)`. -/
theorem seed_slope_weighted_average_identity {a_x a_w a_y r_x r_y s_x s_y : PTm n}
    (hxw : Γ ⊢[PRAAx] le a_x a_w)
    (hwy : Γ ⊢[PRAAx] le a_w a_y)
    (hrx : Γ ⊢[PRAAx] r_x ≐ a_x * s_x)
    (hry : Γ ⊢[PRAAx] r_y ≐ a_y * s_y)
    (hsum : Γ ⊢[PRAAx] r_x + r_y ≐ a_w * (s_x + s_y)) :
    Γ ⊢[PRAAx] monus a_y a_x * s_x ≐ monus a_y a_w * (s_x + s_y) := by
  have hxy : Γ ⊢[PRAAx] le a_x a_y := le_trans hxw hwy
  have hraw : Γ ⊢[PRAAx] a_x * s_x + a_y * s_y ≐ a_w * (s_x + s_y) :=
    (congrAdd hrx.eqSymm hry.eqSymm).eqTrans hsum
  have hL : Γ ⊢[PRAAx] monus a_y a_x * s_x + (a_x * s_x + a_y * s_y) ≐ a_y * (s_x + s_y) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (a_x + monus a_y a_x) * s_x + a_y * s_y).eqTrans
      ((congrAdd (congrMul (eq_add_of_le hxy).eqSymm (.eqRefl s_x)) (.eqRefl (a_y * s_y))).eqTrans
        (by ipra_ring))
  have hR : Γ ⊢[PRAAx] monus a_y a_w * (s_x + s_y) + (a_x * s_x + a_y * s_y) ≐ a_y * (s_x + s_y) :=
    (congrAdd (.eqRefl _) hraw).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] _ ≐ (a_w + monus a_y a_w) * (s_x + s_y)).eqTrans
        (congrMul (eq_add_of_le hwy).eqSymm (.eqRefl (s_x + s_y))))
  exact add_right_cancel (hL.eqTrans hR.eqSymm)

/-- Lower horizontal-fraction bound (`1 / (2 q) ≤ s_x / s_w`, `main.tex` eq. (7816)). -/
theorem seed_horizontal_fraction_lower {a_x a_w a_y q s_x s_w : PTm n}
    (hxy : Γ ⊢[PRAAx] lt a_x a_y)
    (hfrac : Γ ⊢[PRAAx] le (monus a_y a_x) (two * q * monus a_y a_w))
    (hid : Γ ⊢[PRAAx] monus a_y a_x * s_x ≐ monus a_y a_w * s_w) :
    Γ ⊢[PRAAx] le s_w (two * q * s_x) := by
  have hmul : Γ ⊢[PRAAx] le (monus a_y a_x * s_w) (monus a_y a_x * (two * q * s_x)) :=
    le_trans (mul_le_mul_right s_w hfrac)
      (le_congr (.eqRefl _)
        ((by ipra_ring : Γ ⊢[PRAAx] two * q * monus a_y a_w * s_w ≐ two * q * (monus a_y a_w * s_w)).eqTrans
          ((congrMul (.eqRefl (two * q)) hid.eqSymm).eqTrans (by ipra_ring)))
        (le_refl (two * q * monus a_y a_w * s_w)))
  exact mul_le_cancel_at (Common.pos_of_one_le (Common.one_le_monus_of_lt a_x a_y hxy)) hmul

/-- Upper horizontal-fraction bound (`s_x / s_w ≤ 2 / q`, `main.tex` eq. (7816)). -/
theorem seed_horizontal_fraction_upper {a_x a_w a_y q s_x s_w : PTm n}
    (hxy : Γ ⊢[PRAAx] lt a_x a_y)
    (hfrac : Γ ⊢[PRAAx] le (q * monus a_y a_w) (two * monus a_y a_x))
    (hid : Γ ⊢[PRAAx] monus a_y a_x * s_x ≐ monus a_y a_w * s_w) :
    Γ ⊢[PRAAx] le (q * s_x) (two * s_w) := by
  have hmul : Γ ⊢[PRAAx] le (monus a_y a_x * (q * s_x)) (monus a_y a_x * (two * s_w)) :=
    le_trans
      (le_congr
        ((by ipra_ring : Γ ⊢[PRAAx] q * (monus a_y a_x * s_x) ≐ monus a_y a_x * (q * s_x)))
        ((congrMul (.eqRefl q) hid).eqTrans (by ipra_ring))
        (le_refl (q * (monus a_y a_x * s_x))))
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right s_w hfrac))
  exact mul_le_cancel_at (Common.pos_of_one_le (Common.one_le_monus_of_lt a_x a_y hxy)) hmul

/-- Anchor share lower bound (`q s_w ≤ q s_y + 2 s_w`), feeding directly into
`CellQuotientAndPadDisplacement.end_cell_H0_dominates_s_plus`. -/
theorem seed_anchor_share_lower {q s_x s_y s_w : PTm n}
    (hsw : Γ ⊢[PRAAx] s_w ≐ s_x + s_y)
    (hup : Γ ⊢[PRAAx] le (q * s_x) (two * s_w)) :
    Γ ⊢[PRAAx] le (q * s_w) (q * s_y + two * s_w) :=
  le_congr (congrMul (.eqRefl q) hsw.eqSymm) (add_comm (two * s_w) (q * s_y))
    (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (q * s_y) hup))

end LeanProofs.IPRA.Algebra.FiniteAlgebra.LatticeSplitAndFanWalls
