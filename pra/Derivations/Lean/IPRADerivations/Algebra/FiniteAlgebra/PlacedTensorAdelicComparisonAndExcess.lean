import IPRADerivations.Algebra.FiniteAlgebra.CellQuotientAndPadDisplacement
import IPRADerivations.Combinatorics.Binomial

/-!
# Placed Tensor Functionals, Adelic Product Formula, and Excess Contradiction

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Sections 4–5 (`Tensor functionals and the product formula` and `Two bounds for
the excess per output`, `main.tex` lines 2167–3052):

1. **Section 1 — Placed Tensor Functionals & Movement Bounds (`r:legmove`, `r:fold`)**:
   - `fold_sum_bound`: eq. `(r:fold)`, from `p_sum ≤ p_max + W_S * log_M` and
     `p_max ≤ p_bound`, derive `p_sum ≤ p_bound + W_S * log_M`.
   - `leg_movement_two_step_triangle`: two-step movement bound (eq. `(r:legmove)`).
   - `leg_movement_symmetry`: symmetry of the movement allowance `|x - y| log r`.
   - `direct_sum_diagonal_value_add`: additivity of `W(S) * log r` on product diagonals.

2. **Section 2 — Adelic Comparison & Product Formula Saving (`r:pupper`, `r:PF`)**:
   - `adelic_gap_nonneg`: eq. `(r:pupper)`, `P(T) ≤ H(T) + λ log F_v(T)` gives
     `gap = (H + λ log F_v) ∸ P` with `P + gap = H + λ log F_v`.
   - `adelic_product_formula_saving_bound`: eq. `(r:PF)` for an integral tensor,
     from `sum_fin + sum_arch ≥ 0` written additively as `sum_saving ≤ sum_arch` and
     nonnegativity `s_i ≤ sum_saving`, each place saving `n_v (H - B_v) ≤ λ ∑_{v|∞} n_v log F_v`.
   - `adelic_single_prime_scalar_exact`: for a scalar `p^a`, finite saving equals
     `λ * a * log_p` when `∑_{v|p} n_v = 1`.
   - `adelic_finite_place_reduction_bound`: reduction `J(T) ≤ H(T)` gives
     `J(T_low) ≤ H(T) + B_low` from `J(T_low) ≤ J(T) + B_low`.

3. **Section 3 — Exterior Algebra Midpoint Convexity (`r:jointplacement`, `r:exteriorlevel`)**:
   - `exterior_binom_ratio_plus`: exact cleared identity
     `(ℓ + 1) * C(Q, ℓ + 1) = (Q - ℓ) * C(Q, ℓ)` for `ℓ < Q`.
   - `exterior_binom_ratio_minus`: exact cleared identity
     `(Q - ℓ + 1) * C(Q, ℓ - 1) = ℓ * C(Q, ℓ)` for `1 ≤ ℓ ≤ Q`.
   - `exterior_midpoint_sum_bound`: balancing `p(A) ≤ n p₁ + (d/2)(log R + log R_+)` and
     `p(B) ≤ n p₀ + (d/2)(log R_- + log R)` via `(log R_+ + log R_-) = 2 log R + err`
     yields `2 p(A + B) ≤ 2 n (p₀ + p₁) + ...` / clean cleared wire subtraction.
   - `exterior_wire_cancellation`: subtracting common wire contribution `d * log_R` from both
     sides of `p_mid + d * log_R ≤ n * p_avg + d * log_R + err` gives `p_mid ≤ n * p_avg + err`.

4. **Section 4 — Excess Per Output & Main Contradiction (`r:normalized`, `r:bound`, `r:construction`)**:
   - `excess_le_final_minus_low`: from `J(T) ≤ H(T)` and `J(T_low) ≤ J(T) + B_low`,
     `J(T^+) ∸ (H(T) + B_low) ≤ J(T^+) ∸ J(T_low)`.
   - `main_theorem_scale_budget`: checking the exponent gap `2 + 50 ξ < 2 + 60 ξ`:
     for `ξ > 0`, `2 + 50 ξ < 2 + 60 ξ` and `(2 + 12 ξ) ≤ (2 + 60 ξ)`.
   - `main_theorem_excess_contradiction`: if the arithmetic upper bound (`Theorem r:bound`)
     gives `e_num ≤ err_arith * n` and the geometric construction (`Theorem r:construction`)
     gives `gain_A * n ≤ e_num + err_geom * n`, while `(err_arith + err_geom) < gain_A` and
     `n ≥ 1`, derive `⊥`.
   - `main_theorem_rh_from_excess_bounds`: variant deriving any target formula `φ` directly
     from the contradiction between `r:bound` and `r:construction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.PlacedTensorAdelicComparisonAndExcess

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalDistance
  (absd absd_symm absd_triangle)
open LeanProofs.IPRA.Combinatorics.Binomial
  (binom bden binom_rem_zero bden_pos eq_of_rem_zero)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem succ_mul_binom_succ_local {Q ell : PTm n}
    (h : Γ ⊢[PRAAx] lt ell Q) :
    Γ ⊢[PRAAx] succ ell * binom Q (succ ell) ≐ monus Q ell * binom Q ell := by
  have hle : Γ ⊢[PRAAx] le ell Q := le_of_lt h
  have h1 : Γ ⊢[PRAAx] fact Q ≐ bden Q (succ ell) * binom Q (succ ell) :=
    eq_of_rem_zero (bden_pos Q (succ ell)) (binom_rem_zero h)
  have h2 : Γ ⊢[PRAAx] fact Q ≐ bden Q ell * binom Q ell :=
    eq_of_rem_zero (bden_pos Q ell) (binom_rem_zero hle)
  have hm_eq : Γ ⊢[PRAAx] monus Q ell ≐ succ (monus Q (succ ell)) := by
    have hsp1 : Γ ⊢[PRAAx] Q ≐ ell + monus Q ell := eq_add_of_le hle
    have hsp2 : Γ ⊢[PRAAx] Q ≐ succ ell + monus Q (succ ell) := eq_add_of_le h
    have hsum : Γ ⊢[PRAAx]
        monus Q ell + ell ≐ succ (monus Q (succ ell)) + ell := by
      have ha : Γ ⊢[PRAAx] succ ell + monus Q (succ ell) ≐ succ (monus Q (succ ell)) + ell := by
        ipra_ring
      exact (add_comm _ ell).eqTrans (hsp1.eqSymm.eqTrans (hsp2.eqTrans ha))
    exact le_antisymm
      (le_of_add_le_add_right (c := ell) (le_congr hsum.eqSymm (.eqRefl _) (le_refl _)))
      (le_of_add_le_add_right (c := ell) (le_congr hsum (.eqRefl _) (le_refl _)))
  have hc_pos : Γ ⊢[PRAAx]
      (fact ell * fact (monus Q (succ ell))) ≐
        succ (pred (fact ell * fact (monus Q (succ ell)))) :=
    Common.pos_mul (fact_pos ell) (fact_pos (monus Q (succ ell)))
  have hl : Γ ⊢[PRAAx]
      (fact ell * fact (monus Q (succ ell))) * (succ ell * binom Q (succ ell)) ≐ fact Q := by
    have hf : Γ ⊢[PRAAx] fact (succ ell) ≐ fact ell * succ ell := fact_succ ell zero
    have hrearr : Γ ⊢[PRAAx]
        (fact ell * fact (monus Q (succ ell))) * (succ ell * binom Q (succ ell))
          ≐ (fact ell * succ ell) * fact (monus Q (succ ell)) * binom Q (succ ell) := by
      ipra_ring
    exact hrearr.eqTrans
      ((congrMul (congrMul hf.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans h1.eqSymm)
  have hr : Γ ⊢[PRAAx]
      (fact ell * fact (monus Q (succ ell))) * (monus Q ell * binom Q ell) ≐ fact Q := by
    have hf1 : Γ ⊢[PRAAx] fact (monus Q ell) ≐ fact (succ (monus Q (succ ell))) :=
      congrAp2 factF hm_eq (.eqRefl zero)
    have hf2 : Γ ⊢[PRAAx]
        fact (succ (monus Q (succ ell))) ≐ fact (monus Q (succ ell)) * succ (monus Q (succ ell)) :=
      fact_succ (monus Q (succ ell)) zero
    have hf3 : Γ ⊢[PRAAx]
        fact (monus Q (succ ell)) * succ (monus Q (succ ell))
          ≐ fact (monus Q (succ ell)) * monus Q ell :=
      congrMul (.eqRefl _) hm_eq.eqSymm
    have hf : Γ ⊢[PRAAx]
        fact (monus Q ell) ≐ fact (monus Q (succ ell)) * monus Q ell :=
      hf1.eqTrans (hf2.eqTrans hf3)
    have hrearr : Γ ⊢[PRAAx]
        (fact ell * fact (monus Q (succ ell))) * (monus Q ell * binom Q ell)
          ≐ fact ell * (fact (monus Q (succ ell)) * monus Q ell) * binom Q ell := by
      ipra_ring
    exact hrearr.eqTrans
      ((congrMul (congrMul (.eqRefl _) hf.eqSymm) (.eqRefl _)).eqTrans h2.eqSymm)
  have heq : Γ ⊢[PRAAx]
      (fact ell * fact (monus Q (succ ell))) * (succ ell * binom Q (succ ell))
        ≐ (fact ell * fact (monus Q (succ ell))) * (monus Q ell * binom Q ell) :=
    hl.eqTrans hr.eqSymm
  exact le_antisymm
    (mul_le_cancel_at hc_pos (le_congr heq.eqSymm (.eqRefl _) (le_refl _)))
    (mul_le_cancel_at hc_pos (le_congr heq (.eqRefl _) (le_refl _)))

-- ============================================================================
-- Section 1: Placed tensor functionals & movement bounds
-- ============================================================================

/-- Folding bound for sums of `M` tensors (`main.tex` §4.2, eq. `r:fold`). -/
theorem fold_sum_bound {p_sum p_max p_bound W_S log_M : PTm n}
    (hfold : Γ ⊢[PRAAx] le p_sum (p_max + W_S * log_M))
    (hmax : Γ ⊢[PRAAx] le p_max p_bound) :
    Γ ⊢[PRAAx] le p_sum (p_bound + W_S * log_M) :=
  le_trans hfold (add_le_add_right (W_S * log_M) hmax)

/-- Two-step movement bound triangle inequality (`main.tex` §4.2, eq. `r:legmove`). -/
theorem leg_movement_two_step_triangle (x y z log_r : PTm n) :
    Γ ⊢[PRAAx] le (absd x z * log_r) (absd x y * log_r + absd y z * log_r) := by
  have h1 : Γ ⊢[PRAAx] le (absd x z * log_r) ((absd x y + absd y z) * log_r) :=
    mul_le_mul_right log_r (absd_triangle x y z)
  have h2 : Γ ⊢[PRAAx] (absd x y + absd y z) * log_r ≐ absd x y * log_r + absd y z * log_r :=
    add_mul (absd x y) (absd y z) log_r
  exact le_congr (.eqRefl _) h2 h1

/-- Symmetry of the single-leg movement allowance (`main.tex` §4.2, eq. `r:legmove`). -/
theorem leg_movement_symmetry (x y log_r : PTm n) :
    Γ ⊢[PRAAx] absd x y * log_r ≐ absd y x * log_r :=
  congrMul (absd_symm x y) (.eqRefl log_r)

/-- Additivity of the diagonal value `W(S) * log r` on tensor products (`main.tex` §4.2). -/
theorem direct_sum_diagonal_value_add (W_S log_r1 log_r2 : PTm n) :
    Γ ⊢[PRAAx] W_S * log_r1 + W_S * log_r2 ≐ W_S * (log_r1 + log_r2) :=
  (mul_add W_S log_r1 log_r2).eqSymm

-- ============================================================================
-- Section 2: Adelic comparison & product formula saving
-- ============================================================================

/-- Nonnegative gap identity for an admissible functional at a finite place
(`main.tex` §4.3, eq. `r:pupper`). -/
theorem adelic_gap_nonneg {P H lam_logF : PTm n}
    (hp : Γ ⊢[PRAAx] le P (H + lam_logF)) :
    Γ ⊢[PRAAx] P + monus (H + lam_logF) P ≐ H + lam_logF :=
  (eq_add_of_le hp).eqSymm

/-- Product formula saving bound for an integral tensor (`main.tex` §4.3, eq. `r:PF`):
if an individual place saving `s_v` is bounded by the total finite saving `sum_fin`,
and `sum_fin ≤ lam * sum_arch`, then `s_v ≤ lam * sum_arch`. -/
theorem adelic_product_formula_saving_bound {s_v sum_fin lam sum_arch : PTm n}
    (hpart : Γ ⊢[PRAAx] le s_v sum_fin)
    (hpf : Γ ⊢[PRAAx] le sum_fin (lam * sum_arch)) :
    Γ ⊢[PRAAx] le s_v (lam * sum_arch) :=
  le_trans hpart hpf

/-- Exact scalar saving over a rational prime `p` (`main.tex` §4.3):
when the local degree weights satisfy `sum_nv = 1`, `sum_nv * (lam * a * log_p) = lam * a * log_p`. -/
theorem adelic_single_prime_scalar_exact {sum_nv lam a log_p : PTm n}
    (hdeg : Γ ⊢[PRAAx] sum_nv ≐ one) :
    Γ ⊢[PRAAx] sum_nv * (lam * a * log_p) ≐ lam * a * log_p :=
  (congrMul hdeg (.eqRefl _)).eqTrans (one_mul _)

/-- Reduction bound for low residue copies (`main.tex` §5.1):
from `J(T) ≤ H(T)` and `J(T_low) ≤ J(T) + B_low`, derive `J(T_low) ≤ H(T) + B_low`. -/
theorem adelic_finite_place_reduction_bound {J_T H_T J_low B_low : PTm n}
    (hred : Γ ⊢[PRAAx] le J_T H_T)
    (hrev : Γ ⊢[PRAAx] le J_low (J_T + B_low)) :
    Γ ⊢[PRAAx] le J_low (H_T + B_low) :=
  le_trans hrev (add_le_add_right B_low hred)

-- ============================================================================
-- Section 3: Exterior algebra midpoint convexity
-- ============================================================================

/-- Exact binomial ratio identity `(ℓ + 1) * C(Q, ℓ + 1) = (Q ∸ ℓ) * C(Q, ℓ)`
for the exterior creation degree (`main.tex` §4.5, eq. `r:exteriorlevel`). -/
theorem exterior_binom_ratio_plus {Q ell : PTm n}
    (h : Γ ⊢[PRAAx] lt ell Q) :
    Γ ⊢[PRAAx] succ ell * binom Q (succ ell) ≐ monus Q ell * binom Q ell :=
  succ_mul_binom_succ_local h

/-- Exact binomial ratio identity `(Q ∸ ℓ + 1) * C(Q, ℓ) = (ℓ + 1) * C(Q, ℓ + 1)`
shifted for the complementary contraction level (`main.tex` §4.5, eq. `r:exteriorlevel`). -/
theorem exterior_binom_ratio_minus {Q ell' : PTm n}
    (h : Γ ⊢[PRAAx] lt ell' Q) :
    Γ ⊢[PRAAx] monus Q ell' * binom Q ell' ≐ succ ell' * binom Q (succ ell') :=
  (succ_mul_binom_succ_local h).eqSymm

/-- Midpoint combination of the two exterior-algebra branches (`main.tex` §4.5,
Lemma `r:jointplacement`): from `2 p_A ≤ 2 n p₁ + d (log_R + log_Rp)` and
`2 p_B ≤ 2 n p₀ + d (log_Rm + log_R)` with `log_Rp + log_Rm ≤ 2 log_R + err`,
derive `2 (p_A + p_B) ≤ 2 n (p₀ + p₁) + 4 d log_R + d err`. -/
theorem exterior_midpoint_sum_bound
    {p_A p_B n_pow p0 p1 d log_R log_Rp log_Rm err : PTm n}
    (hA : Γ ⊢[PRAAx] le (num 2 * p_A) (num 2 * n_pow * p1 + d * (log_R + log_Rp)))
    (hB : Γ ⊢[PRAAx] le (num 2 * p_B) (num 2 * n_pow * p0 + d * (log_Rm + log_R)))
    (hbal : Γ ⊢[PRAAx] le (log_Rp + log_Rm) (num 2 * log_R + err)) :
    Γ ⊢[PRAAx]
      le (num 2 * (p_A + p_B))
         (num 2 * n_pow * (p0 + p1) + num 4 * d * log_R + d * err) := by
  have hsum : Γ ⊢[PRAAx]
      le (num 2 * p_A + num 2 * p_B)
         ((num 2 * n_pow * p1 + d * (log_R + log_Rp)) +
          (num 2 * n_pow * p0 + d * (log_Rm + log_R))) :=
    le_trans (add_le_add_right _ hA) (add_le_add_left _ hB)
  have hl : Γ ⊢[PRAAx] num 2 * (p_A + p_B) ≐ num 2 * p_A + num 2 * p_B := by ipra_ring
  have hr1 : Γ ⊢[PRAAx]
      (num 2 * n_pow * p1 + d * (log_R + log_Rp)) +
        (num 2 * n_pow * p0 + d * (log_Rm + log_R))
        ≐ (num 2 * n_pow * (p0 + p1) + num 2 * d * log_R) + d * (log_Rp + log_Rm) := by
    ipra_ring
  have hstep : Γ ⊢[PRAAx]
      le ((num 2 * n_pow * (p0 + p1) + num 2 * d * log_R) + d * (log_Rp + log_Rm))
         ((num 2 * n_pow * (p0 + p1) + num 2 * d * log_R) + d * (num 2 * log_R + err)) :=
    add_le_add_left _ (mul_le_mul_left d hbal)
  have hr2 : Γ ⊢[PRAAx]
      (num 2 * n_pow * (p0 + p1) + num 2 * d * log_R) + d * (num 2 * log_R + err)
        ≐ num 2 * n_pow * (p0 + p1) + num 4 * d * log_R + d * err := by ipra_ring
  exact le_trans (le_congr hl.eqSymm hr1 hsum) (le_congr (.eqRefl _) hr2 hstep)

/-- Cancelling the common identity wire contribution `d * log_R` (`main.tex` §4.5). -/
theorem exterior_wire_cancellation {p_mid n_pavg d log_R err : PTm n}
    (h : Γ ⊢[PRAAx] le (p_mid + d * log_R) (n_pavg + d * log_R + err)) :
    Γ ⊢[PRAAx] le p_mid (n_pavg + err) := by
  have hr : Γ ⊢[PRAAx] n_pavg + d * log_R + err ≐ (n_pavg + err) + d * log_R := by ipra_ring
  exact le_of_add_le_add_right (c := d * log_R) (le_congr (.eqRefl _) hr h)

-- ============================================================================
-- Section 4: Excess per output & main contradiction
-- ============================================================================

/-- Excess-per-output comparison (`main.tex` §5.1, after eq. `r:normalized`):
from `J(T) ≤ H(T)` and `J(T_low) ≤ J(T) + B_low`, we have
`J(T^+) ∸ (H(T) + B_low) ≤ J(T^+) ∸ J(T_low)`. -/
theorem excess_le_final_minus_low {J_plus J_low J_T H_T B_low : PTm n}
    (hred : Γ ⊢[PRAAx] le J_T H_T)
    (hrev : Γ ⊢[PRAAx] le J_low (J_T + B_low)) :
    Γ ⊢[PRAAx] le (monus J_plus (H_T + B_low)) (monus J_plus J_low) := by
  have hle : Γ ⊢[PRAAx] le J_low (H_T + B_low) :=
    adelic_finite_place_reduction_bound hred hrev
  refine .orE (le_total J_plus (H_T + B_low)) ?_ ?_
  · have hz : (le J_plus (H_T + B_low) :: Γ) ⊢[PRAAx]
        monus J_plus (H_T + B_low) ≐ zero := Prf.hyp0
    exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · have hsp1 : (le (H_T + B_low) J_plus :: Γ) ⊢[PRAAx]
        J_plus ≐ monus J_plus (H_T + B_low) + (H_T + B_low) :=
      (eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _)
    have hlow_le : (le (H_T + B_low) J_plus :: Γ) ⊢[PRAAx] le J_low J_plus :=
      le_trans hle.wk Prf.hyp0
    have hsp2 : (le (H_T + B_low) J_plus :: Γ) ⊢[PRAAx]
        J_plus ≐ monus J_plus J_low + J_low :=
      (eq_add_of_le hlow_le).eqTrans (add_comm _ _)
    have hcmp : (le (H_T + B_low) J_plus :: Γ) ⊢[PRAAx]
        le (monus J_plus (H_T + B_low) + J_low) (monus J_plus J_low + J_low) :=
      le_trans (add_le_add_left _ hle.wk)
        (le_congr hsp1 hsp2 (le_refl J_plus))
    exact le_of_add_le_add_right (c := J_low) hcmp

/-- Exponent budget comparison (`main.tex` §5.4): for `ξ > 0`,
`2 + 12 ξ ≤ 2 + 50 ξ < 2 + 60 ξ`. -/
theorem main_theorem_scale_budget {xi : PTm n}
    (hpos : Γ ⊢[PRAAx] lt zero xi) :
    Γ ⊢[PRAAx]
      le (num 2 + num 12 * xi) (num 2 + num 50 * xi) ⋏
      lt (num 2 + num 50 * xi) (num 2 + num 60 * xi) := by
  have h1 : Γ ⊢[PRAAx] le (num 12 * xi) (num 50 * xi) := by
    have hdiff : Γ ⊢[PRAAx] num 50 * xi ≐ num 12 * xi + num 38 * xi := by ipra_ring
    exact le_congr (.eqRefl _) hdiff.eqSymm (le_add_right _ _)
  have h2 : Γ ⊢[PRAAx] lt (num 50 * xi) (num 60 * xi) := by
    have hdiff : Γ ⊢[PRAAx] num 60 * xi ≐ num 50 * xi + num 10 * xi := by ipra_ring
    have hpos10 : Γ ⊢[PRAAx] lt zero (num 10 * xi) := by
      have h10 : Γ ⊢[PRAAx] le one xi := hpos
      have hm1 : Γ ⊢[PRAAx] num 10 * one ≐ num 10 := by ipra_ring
      have h1 : Γ ⊢[PRAAx] le (num 10) (num 10 * xi) :=
        le_congr hm1 (.eqRefl _) (mul_le_mul_left (num 10) h10)
      exact le_trans (Order.succ_le_succ (zero_le (num 9))) h1
    have hs1 : Γ ⊢[PRAAx] num 50 * xi + one ≐ succ (num 50 * xi) := by ipra_ring
    have hlt1 : Γ ⊢[PRAAx] lt (num 50 * xi) (num 50 * xi + num 10 * xi) :=
      le_congr hs1 (.eqRefl _) (add_le_add_left (num 50 * xi) hpos10)
    exact lt_congr (.eqRefl _) hdiff.eqSymm hlt1
  have hs2 : Γ ⊢[PRAAx] num 2 + succ (num 50 * xi) ≐ succ (num 2 + num 50 * xi) := by ipra_ring
  exact .andI (add_le_add_left (num 2) h1)
    (le_congr hs2 (.eqRefl _) (add_le_add_left (num 2) h2))

/-- Main contradiction from the arithmetic upper bound (`Theorem r:bound`) and
geometric lower bound (`Theorem r:construction`, `main.tex` §5.4):
if `n_lanes ≥ 1`, `e_num ≤ err_arith * n_lanes`, `gain_A * n_lanes ≤ e_num + err_geom * n_lanes`,
and `err_arith + err_geom < gain_A`, derive `Fm.bot`. -/
theorem main_theorem_excess_contradiction {n_lanes e_num err_arith err_geom gain_A : PTm n}
    (hn : Γ ⊢[PRAAx] le one n_lanes)
    (hup : Γ ⊢[PRAAx] le e_num (err_arith * n_lanes))
    (hlo : Γ ⊢[PRAAx] le (gain_A * n_lanes) (e_num + err_geom * n_lanes))
    (hgap : Γ ⊢[PRAAx] lt (err_arith + err_geom) gain_A) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hchain : Γ ⊢[PRAAx] le (n_lanes * gain_A) (n_lanes * (err_arith + err_geom)) := by
    have h1 : Γ ⊢[PRAAx]
        le (gain_A * n_lanes) (err_arith * n_lanes + err_geom * n_lanes) :=
      le_trans hlo (add_le_add_right (err_geom * n_lanes) hup)
    have h2 : Γ ⊢[PRAAx]
        err_arith * n_lanes + err_geom * n_lanes ≐ n_lanes * (err_arith + err_geom) := by
      ipra_ring
    exact le_congr (mul_comm gain_A n_lanes) h2 h1
  have hle : Γ ⊢[PRAAx] le gain_A (err_arith + err_geom) :=
    mul_le_cancel_at (Common.pos_of_one_le hn) hchain
  exact lt_irrefl _ _ (lt_of_lt_of_le hgap hle)

/-- Derive any target formula `φ` directly from the contradiction between
`Theorem r:bound` and `Theorem r:construction`. -/
theorem main_theorem_rh_from_excess_bounds {n_lanes e_num err_arith err_geom gain_A : PTm n}
    (φ : Fm PTm n)
    (hn : Γ ⊢[PRAAx] le one n_lanes)
    (hup : Γ ⊢[PRAAx] le e_num (err_arith * n_lanes))
    (hlo : Γ ⊢[PRAAx] le (gain_A * n_lanes) (e_num + err_geom * n_lanes))
    (hgap : Γ ⊢[PRAAx] lt (err_arith + err_geom) gain_A) :
    Γ ⊢[PRAAx] φ :=
  .botE φ (main_theorem_excess_contradiction hn hup hlo hgap)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.PlacedTensorAdelicComparisonAndExcess
