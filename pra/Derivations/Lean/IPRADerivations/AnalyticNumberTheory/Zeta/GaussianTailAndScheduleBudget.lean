import IPRADerivations.AnalyticNumberTheory.Zeta.GaussianClusterPrimeExcess
import IPRADerivations.Probability.IndependentConcentrationAndNetSelection

/-!
# Dyadic Gaussian Shell Tails, Constructive Cluster Schedule, and Prime-Excess Closure

General embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` imports) of the
dyadic tail budgets and constructive primitive-recursive Gaussian schedule closing the open
parameters of `GaussianClusterPrimeExcess` (cf. `pra/Derivations/RH-PRIME-BANDS.md` §§"Choosing a
group of nearby terms with a common window" and "Two candidate periods suffice for a quantitative
interval bound"):

1. **Section 1 — Dyadic Halving Geometric & Linear-Geometric Shell Sums**:
   - `halving_geometric_telescope`, `halving_geometric_sum_le`:
     for `∀ m < S, 2 · W(m + 1) ≤ W(m)`, `∑_{m < S} W(m) + 2 · W(S) ≤ 2 · W(0)` and hence
     `∑_{m < S} W(m) ≤ 2 · W(0)`.
   - `linearWeightBody`, `inst2_linearWeightBody`, `halving_linear_geometric_telescope`,
     `halving_linear_geometric_sum_le`, `halving_linear_geometric_four_le`:
     `∑_{m < S} m · W(m) + 2 · S · W(S) ≤ 2 · ∑_{m < S} W(m) ≤ 4 · W(0)`.
   - `affineShellBody`, `inst2_affineShellBody`, `halving_affine_shell_tail_le`:
     if `∀ m < S, T(m) ≤ (A + B · m) · W(m)` and `∀ m < S, 2 · W(m + 1) ≤ W(m)`, then
     `∑_{m < S} T(m) ≤ (2 A + 4 B) · W(0)`.

2. **Section 2 — Far-Mode & High-Ordinate Tail Budget Closure**:
   - `far_mode_decay_budget`, `far_mode_uniform_decay_budget`:
     clears `2^{K_far} · E_far ≤ Peak` and `4 · Peak · (M ∸ 1) ≤ 2^{K_far} · M_cl` into
     `4 · E_far · (M ∸ 1) ≤ M_cl`.
   - `high_ordinate_tail_budget`:
     combines `halving_affine_shell_tail_le` with `2^{K_tail} · W(0) ≤ Peak` and
     `4 · (2 A + 4 B) · Peak ≤ 2^{K_tail} · M_cl` to give `4 · ∑_{m < S} T(m) ≤ M_cl`.
   - `combined_cluster_error_budget`:
     four quarter-budgets discharge `B_target + E_far · (M ∸ 1) + E_tail + E_ram + E_higher ≤ M_cl`.

3. **Section 3 — Constructive Primitive-Recursive Gaussian Schedule (`r_j ↦ L_j ↦ m_j ↦ r_{j+1}`)**:
   - `schedParams`, `stepLogScale`, `stepPrecision`, `nextRadius`, `gaussianScheduleF`,
     `gaussianScheduleBody`.
   - `gaussianSchedule_zero`, `gaussianSchedule_succ`, `gaussianSchedule_one_le`,
     `gaussianSchedule_increasing`, `gaussianSchedule_step_bounds`.

4. **Section 4 — Scheduled Cluster Dichotomy & Prime-Excess Witness Endpoint**:
   - `scheduled_cluster_dichotomy`: combines `GaussianClusterPrimeExcess.cluster_split` and
     `phase_drift_eighth` with `gaussianSchedule_increasing` and `gaussianSchedule_step_bounds`.
   - `scheduled_explicit_formula_prime_excess`: combines `combined_cluster_error_budget`,
     `explicit_formula_unramified_prime_lower`, and `gaussian_cluster_prime_excess_witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GaussianTailAndScheduleBudget

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GaussianClusterPrimeExcess
  (heightCost clusterPrecision phaseDriftThreshold rateGap closePair phaseClose phaseSide
   nearPeak increasing peak cluster cluster_split phase_drift_eighth
   gaussian_cluster_prime_excess_witness)
open LeanProofs.IPRA.AnalyticNumberTheory.DilationAveragedPrimeConverse (lowerWitnessTest)
open LeanProofs.IPRA.DiophantineNumberTheory.PrimePowerProximity
  (intervalEtaDen periodCount periodBound)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sum_succ' (body : PTm 2) (y x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (succ y) x ≐ ap2 (sumF body) y x + inst2 body y x :=
  sum_succ body y x

private theorem subst_inst2_inst (W : PTm 2) (t x : PTm n) :
    Syn.subst (Syn.inst t) (inst2 W (var 0) (Syn.shift x)) = inst2 W t x := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext i; fin_cases i <;> simp [Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]

private theorem subst_inst2_zero_shift (W : PTm 2) (t x : PTm n) :
    Syn.subst (Syn.inst t) (inst2 W zero (Syn.shift x)) = inst2 W zero x := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext i; fin_cases i <;> simp [ConciseIPRA.PTm.subst_zero, Syn.subst_inst_shift]

private theorem subst_inst2_repl (W : PTm 2) (t : PTm (n + 1)) (x : PTm n) :
    Syn.subst (Syn.repl t) (inst2 W (var 0) (Syn.shift x)) = inst2 W t (Syn.shift x) := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext i; fin_cases i <;> simp [Syn.subst_var, Syn.repl_zero, subst_repl_shift]

private theorem subst_inst2_zero_repl (W : PTm 2) (t : PTm (n + 1)) (x : PTm n) :
    Syn.subst (Syn.repl t) (inst2 W zero (Syn.shift x)) = inst2 W zero (Syn.shift x) := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext i; fin_cases i <;> simp [ConciseIPRA.PTm.subst_zero, subst_repl_shift]

private theorem two_mul_ptm (a : PTm n) : Γ ⊢[PRAAx] two * a ≐ a + a := by
  ipra_ring

private theorem subst_pw_local {k m : ℕ} (σ : Fin k → PTm m) (b e : PTm k) :
    Syn.subst σ (pw b e) = pw (Syn.subst σ b) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem subst_periodCount {k m : ℕ} (σ : Fin k → PTm m) (q H : PTm k) :
    Syn.subst σ (periodCount q H) = periodCount (Syn.subst σ q) (Syn.subst σ H) := by
  simp only [periodCount, PTm.subst_mul]

private theorem subst_periodBound {k m : ℕ} (σ : Fin k → PTm m) (q H : PTm k) :
    Syn.subst σ (periodBound q H) = periodBound (Syn.subst σ q) (Syn.subst σ H) := by
  simp only [periodBound, subst_pw_local, subst_periodCount]

private theorem subst_intervalEtaDen {k m : ℕ} (σ : Fin k → PTm m) (q H : PTm k) :
    Syn.subst σ (intervalEtaDen q H) = intervalEtaDen (Syn.subst σ q) (Syn.subst σ H) := by
  have h4 : Syn.subst σ (num 4) = num 4 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [intervalEtaDen, PTm.subst_mul, subst_periodCount, subst_periodBound, h4]

private theorem subst_clusterPrecision {k m : ℕ} (σ : Fin k → PTm m) (q H : PTm k) :
    Syn.subst σ (clusterPrecision q H) = clusterPrecision (Syn.subst σ q) (Syn.subst σ H) := by
  have h8 : Syn.subst σ (num 8) = num 8 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [clusterPrecision, PTm.subst_mul, subst_intervalEtaDen, h8]

private theorem subst_phaseDriftThreshold {k m : ℕ} (σ : Fin k → PTm m) (C H L : PTm k) :
    Syn.subst σ (phaseDriftThreshold C H L) =
      phaseDriftThreshold (Syn.subst σ C) (Syn.subst σ H) (Syn.subst σ L) := by
  have h2 : Syn.subst σ (two : PTm k) = two := by
    simp only [two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have h3 : Syn.subst σ (num 3) = num 3 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have h8 : Syn.subst σ (num 8) = num 8 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [phaseDriftThreshold, PTm.subst_mul, PTm.subst_add, h2, h3, h8]

private theorem subst_heightCost {k m : ℕ} (σ : Fin k → PTm m) (C : PTm k) :
    Syn.subst σ (heightCost C) = heightCost (Syn.subst σ C) := by
  have h2 : Syn.subst σ (two : PTm k) = two := by
    simp only [two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have h11 : Syn.subst σ (num 11) = num 11 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [heightCost, PTm.subst_mul, PTm.subst_add, h2, h11]

/-! ## Section 1: Dyadic Halving Geometric and Linear-Geometric Shell Sums -/

/-- Telescoping halving geometric bound: if `2 · W(m + 1) ≤ W(m)` for all `m < S`, then
`∑_{m < S} W(m) + 2 · W(S) ≤ 2 · W(0)`. -/
theorem halving_geometric_telescope (W : PTm 2) (S x : PTm n)
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF W) S x + two * inst2 W S x) (two * inst2 W zero x) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF W) (var 0) (Syn.shift x) + two * inst2 W (var 0) (Syn.shift x))
      (two * inst2 W zero (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    refine qfIndUpTo S (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
        two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        subst_inst2_inst, subst_inst2_zero_shift]
      have hz : Γ ⊢[PRAAx] ap2 (sumF W) zero x ≐ zero := sum_zero W x
      exact le_congr ((congrAdd hz (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _) (le_refl _)
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
        two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        subst_inst2_repl, subst_inst2_zero_repl]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx]
          le (ap2 (sumF W) (var 0) (Syn.shift x) + two * inst2 W (var 0) (Syn.shift x))
            (two * inst2 W zero (Syn.shift x)) := Prf.hyp1
      have hh : Δ ⊢[PRAAx]
          le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)) :=
        (hhalf.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have eS : Δ ⊢[PRAAx]
          ap2 (sumF W) (succ (var 0)) (Syn.shift x) ≐
            ap2 (sumF W) (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) :=
        sum_succ' W (var 0) (Syn.shift x)
      have h1 : Δ ⊢[PRAAx]
          le (ap2 (sumF W) (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) +
                two * inst2 W (succ (var 0)) (Syn.shift x))
             (ap2 (sumF W) (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) +
                inst2 W (var 0) (Syn.shift x)) :=
        add_le_add_left _ hh
      have hL : Δ ⊢[PRAAx]
          ap2 (sumF W) (succ (var 0)) (Syn.shift x) + two * inst2 W (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF W) (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) +
            two * inst2 W (succ (var 0)) (Syn.shift x) :=
        congrAdd eS (.eqRefl _)
      have hR : Δ ⊢[PRAAx]
          ap2 (sumF W) (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) +
            inst2 W (var 0) (Syn.shift x) ≐
          ap2 (sumF W) (var 0) (Syn.shift x) + two * inst2 W (var 0) (Syn.shift x) :=
        (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) (two_mul_ptm _).eqSymm)
      exact le_trans (le_congr hL.eqSymm hR h1) ih
  simpa only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
    two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    subst_inst2_inst, subst_inst2_zero_shift] using main

/-- Halving geometric sum bound: if `2 · W(m + 1) ≤ W(m)` for all `m < S`, then
`∑_{m < S} W(m) ≤ 2 · W(0)`. -/
theorem halving_geometric_sum_le (W : PTm 2) (S x : PTm n)
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF W) S x) (two * inst2 W zero x) :=
  le_trans (le_add_right _ _) (halving_geometric_telescope W S x hhalf)

/-- Linearly weighted shell body `m · W(m, x)` over `0 = m`, `1 = x`. -/
def linearWeightBody (W : PTm 2) : PTm 2 := var 0 * W

theorem inst2_linearWeightBody (W : PTm 2) (m x : PTm n) :
    inst2 (linearWeightBody W) m x = m * inst2 W m x := by
  simp only [linearWeightBody, inst2, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero]

/-- Telescoping linear-geometric halving bound: if `2 · W(m + 1) ≤ W(m)` for all `m < S`, then
`∑_{m < S} m · W(m) + 2 · S · W(S) ≤ 2 · ∑_{m < S} W(m)`. -/
theorem halving_linear_geometric_telescope (W : PTm 2) (S x : PTm n)
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (linearWeightBody W)) S x + two * S * inst2 W S x)
      (two * ap2 (sumF W) S x) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
          two * var 0 * inst2 W (var 0) (Syn.shift x))
      (two * ap2 (sumF W) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    refine qfIndUpTo S (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
        two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      ipra_rw [sum_zero (linearWeightBody W) x, sum_zero W x]
      ipra_le 0
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
        two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, subst_inst2_repl]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx]
          le (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
                two * var 0 * inst2 W (var 0) (Syn.shift x))
            (two * ap2 (sumF W) (var 0) (Syn.shift x)) := Prf.hyp1
      have hh : Δ ⊢[PRAAx]
          le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)) :=
        (hhalf.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have eL := sum_succ' (Γ := Δ) (linearWeightBody W) (var 0) (Syn.shift x)
      rw [inst2_linearWeightBody] at eL
      have eW := sum_succ' (Γ := Δ) W (var 0) (Syn.shift x)
      have hsucc : Δ ⊢[PRAAx]
          le (two * succ (var 0) * inst2 W (succ (var 0)) (Syn.shift x))
            (var 0 * inst2 W (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x)) := by
        have hmul : Δ ⊢[PRAAx]
            le ((var 0 + one) * (two * inst2 W (succ (var 0)) (Syn.shift x)))
              ((var 0 + one) * inst2 W (var 0) (Syn.shift x)) :=
          mul_le_mul_left _ hh
        have e1 : Δ ⊢[PRAAx]
            two * succ (var 0) * inst2 W (succ (var 0)) (Syn.shift x) ≐
            (var 0 + one) * (two * inst2 W (succ (var 0)) (Syn.shift x)) := by
          ipra_ring
        have e2 : Δ ⊢[PRAAx]
            (var 0 + one) * inst2 W (var 0) (Syn.shift x) ≐
            var 0 * inst2 W (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x) := by
          ipra_ring
        exact le_congr e1.eqSymm e2 hmul
      have hmid : Δ ⊢[PRAAx]
          le ((ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
                var 0 * inst2 W (var 0) (Syn.shift x)) +
                two * succ (var 0) * inst2 W (succ (var 0)) (Syn.shift x))
             ((ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
                two * var 0 * inst2 W (var 0) (Syn.shift x)) +
                two * inst2 W (var 0) (Syn.shift x)) := by
        have hstep := add_le_add_left
          (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
            var 0 * inst2 W (var 0) (Syn.shift x)) hsucc
        have eR : Δ ⊢[PRAAx]
            (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
              var 0 * inst2 W (var 0) (Syn.shift x)) +
              (var 0 * inst2 W (var 0) (Syn.shift x) + inst2 W (var 0) (Syn.shift x)) ≐
            (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
              two * var 0 * inst2 W (var 0) (Syn.shift x)) +
              inst2 W (var 0) (Syn.shift x) := by
          ipra_ring
        exact le_trans (le_congr (.eqRefl _) eR hstep)
          (add_le_add_left _ (le_trans (le_add_left _ _) (le_congr (.eqRefl _) (two_mul_ptm _).eqSymm (le_refl _))))
      have hfin : Δ ⊢[PRAAx]
          le ((ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
                two * var 0 * inst2 W (var 0) (Syn.shift x)) +
                two * inst2 W (var 0) (Syn.shift x))
             (two * ap2 (sumF W) (var 0) (Syn.shift x) +
                two * inst2 W (var 0) (Syn.shift x)) :=
        add_le_add_right _ ih
      have eTopL : Δ ⊢[PRAAx]
          ap2 (sumF (linearWeightBody W)) (succ (var 0)) (Syn.shift x) +
            two * succ (var 0) * inst2 W (succ (var 0)) (Syn.shift x) ≐
          (ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift x) +
            var 0 * inst2 W (var 0) (Syn.shift x)) +
            two * succ (var 0) * inst2 W (succ (var 0)) (Syn.shift x) :=
        congrAdd eL (.eqRefl _)
      have eTopR : Δ ⊢[PRAAx]
          two * ap2 (sumF W) (var 0) (Syn.shift x) + two * inst2 W (var 0) (Syn.shift x) ≐
          two * ap2 (sumF W) (succ (var 0)) (Syn.shift x) :=
        (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) eW.eqSymm)
      exact le_congr eTopL.eqSymm eTopR (le_trans hmid hfin)
  simpa only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
    two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst2_inst] using main

/-- Linear-geometric halving bound: `∑_{m < S} m · W(m) ≤ 2 · ∑_{m < S} W(m)`. -/
theorem halving_linear_geometric_sum_le (W : PTm 2) (S x : PTm n)
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (linearWeightBody W)) S x) (two * ap2 (sumF W) S x) :=
  le_trans (le_add_right _ _) (halving_linear_geometric_telescope W S x hhalf)

/-- Closed linear-geometric halving bound: `∑_{m < S} m · W(m) ≤ 4 · W(0)`. -/
theorem halving_linear_geometric_four_le (W : PTm 2) (S x : PTm n)
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift x)) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (linearWeightBody W)) S x) (num 4 * inst2 W zero x) := by
  have h1 := halving_linear_geometric_sum_le W S x hhalf
  have h2 := halving_geometric_sum_le W S x hhalf
  ipra_le sl h1 + 2 * sl h2

/-- Affine-weighted shell body `(A + B · m) · W(m, xW)` with packed parameter `pairT A (pairT B xW)`. -/
def affineShellBody (W : PTm 2) : PTm 2 :=
  (fstT (var 1) + fstT (sndT (var 1)) * var 0) * inst2 W (var 0) (sndT (sndT (var 1)))

theorem inst2_affineShellBody (W : PTm 2) (m A B xW : PTm n) :
    Γ ⊢[PRAAx] inst2 (affineShellBody W) m (pairT A (pairT B xW)) ≐
      (A + B * m) * inst2 W m xW := by
  have hA := fst_pair (Γ := Γ) A (pairT B xW)
  have hB := (snd_pair (Γ := Γ) A (pairT B xW)).fstE
  have hx := (snd_pair (Γ := Γ) A (pairT B xW)).sndE
  have hsub : inst2 (affineShellBody W) m (pairT A (pairT B xW)) =
      (fstT (pairT A (pairT B xW)) + fstT (sndT (pairT A (pairT B xW))) * m) *
        inst2 W m (sndT (sndT (pairT A (pairT B xW)))) := by
    simp only [affineShellBody, inst2, PTm.subst_mul, PTm.subst_add,
      subst_fstT, subst_sndT, Syn.subst_var, Syn.subst_subst]
    congr 2
    funext i; fin_cases i <;> simp [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact congrMul (congrAdd hA (congrMul hB (.eqRefl m))) (congrInst2 W (.eqRefl m) hx)

/-- **Affine-Multiplicity High-Ordinate Shell Tail Bound**: if every shell `m < S` satisfies
`T(m) ≤ (A + B · m) · W(m)` and `2 · W(m + 1) ≤ W(m)`, then
`∑_{m < S} T(m) ≤ (2 A + 4 B) · W(0)`. -/
theorem halving_affine_shell_tail_le (T W : PTm 2) (S A B xT xW : PTm n)
    (hdom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 T (var 0) (Syn.shift xT))
         ((Syn.shift A + Syn.shift B * var 0) * inst2 W (var 0) (Syn.shift xW))))
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift xW)) (inst2 W (var 0) (Syn.shift xW)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF T) S xT) ((two * A + num 4 * B) * inst2 W zero xW) := by
  have hsum_le : Γ ⊢[PRAAx]
      le (ap2 (sumF T) S xT)
         (A * ap2 (sumF W) S xW + B * ap2 (sumF (linearWeightBody W)) S xW) := by
    let P : Fm PTm (n + 1) :=
      le (ap2 (sumF T) (var 0) (Syn.shift xT))
         (Syn.shift A * ap2 (sumF W) (var 0) (Syn.shift xW) +
          Syn.shift B * ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift xW))
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
      refine qfIndUpTo S (le_QF _ _) ?_ ?_
      · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        ipra_rw [sum_zero T xT, sum_zero W xW, sum_zero (linearWeightBody W) xW]
        ipra_le 0
      · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift S) :: P :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] P := Prf.hyp1
        have hd : Δ ⊢[PRAAx]
            le (inst2 T (var 0) (Syn.shift xT))
               ((Syn.shift A + Syn.shift B * var 0) * inst2 W (var 0) (Syn.shift xW)) :=
          (hdom.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
        have eT := sum_succ' (Γ := Δ) T (var 0) (Syn.shift xT)
        have eW := sum_succ' (Γ := Δ) W (var 0) (Syn.shift xW)
        have eL := sum_succ' (Γ := Δ) (linearWeightBody W) (var 0) (Syn.shift xW)
        rw [inst2_linearWeightBody] at eL
        have hstep := le_trans (add_le_add_right _ ih) (add_le_add_left _ hd)
        have eR : Δ ⊢[PRAAx]
            (Syn.shift A * ap2 (sumF W) (var 0) (Syn.shift xW) +
              Syn.shift B * ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift xW)) +
              (Syn.shift A + Syn.shift B * var 0) * inst2 W (var 0) (Syn.shift xW) ≐
            Syn.shift A * ap2 (sumF W) (succ (var 0)) (Syn.shift xW) +
              Syn.shift B * ap2 (sumF (linearWeightBody W)) (succ (var 0)) (Syn.shift xW) := by
          have e1 : Δ ⊢[PRAAx]
              Syn.shift A * ap2 (sumF W) (succ (var 0)) (Syn.shift xW) ≐
              Syn.shift A * ap2 (sumF W) (var 0) (Syn.shift xW) +
                Syn.shift A * inst2 W (var 0) (Syn.shift xW) :=
            (congrMul (.eqRefl _) eW).eqTrans (mul_add _ _ _)
          have e2 : Δ ⊢[PRAAx]
              Syn.shift B * ap2 (sumF (linearWeightBody W)) (succ (var 0)) (Syn.shift xW) ≐
              Syn.shift B * ap2 (sumF (linearWeightBody W)) (var 0) (Syn.shift xW) +
                Syn.shift B * (var 0 * inst2 W (var 0) (Syn.shift xW)) :=
            (congrMul (.eqRefl _) eL).eqTrans (mul_add _ _ _)
          refine .eqTrans ?_ (congrAdd e1 e2).eqSymm
          ipra_ring
        exact le_congr eT.eqSymm eR hstep
    simpa only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main
  have hG := halving_geometric_sum_le W S xW hhalf
  have hL := halving_linear_geometric_four_le W S xW hhalf
  ipra_le sl hsum_le + 𝔞 A * sl hG + 𝔞 B * sl hL

/-! ## Section 2: Dyadic Rate-Gap Far-Mode and High-Ordinate Tail Budget Closure -/

/-- Clearing a dyadic far-mode decay bound `2^{K_far} · E_far ≤ Peak` against
`4 · Peak · (M ∸ 1) ≤ 2^{K_far} · M_cl` yields the quarter-budget `4 · E_far · (M ∸ 1) ≤ M_cl`. -/
theorem far_mode_decay_budget (E_far Peak M M_cl K_far : PTm n)
    (hdec : Γ ⊢[PRAAx] le (pw two K_far * E_far) Peak)
    (hscale : Γ ⊢[PRAAx] le (num 4 * Peak * monus M one) (pw two K_far * M_cl)) :
    Γ ⊢[PRAAx] le (num 4 * E_far * monus M one) M_cl := by
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two K_far)
  ipra_le 4 * 𝔞 (monus M one) * sl hdec + sl hscale

/-- Uniform far-mode quarter-budget: if every far mode `i < M` satisfies
`2^{K_far} · Re_neg(i) ≤ Peak` and `4 · Peak · (M ∸ 1) ≤ 2^{K_far} · M_cl`, then every far mode
satisfies `4 · Re_neg(i) · (M ∸ 1) ≤ M_cl`. -/
theorem far_mode_uniform_decay_budget (C_ind Re_neg : PTm 2)
    (M z xN Peak M_cl K_far : PTm n)
    (hdec : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (pw two (Syn.shift K_far) * inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift Peak)))
    (hscale : Γ ⊢[PRAAx] le (num 4 * Peak * monus M one) (pw two K_far * M_cl)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (num 4 * inst2 Re_neg (var 0) (Syn.shift xN) * monus (Syn.shift M) one)
         (Syn.shift M_cl)) := by
  refine .allI (.impI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) :=
    (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) :: lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have hd : Δ ⊢[PRAAx]
      le (pw two (Syn.shift K_far) * inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift Peak) :=
    ((hdec.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp1).impE Prf.hyp0
  have hsh := hscale.shift
  simp only [Fm.shift, subst_le, PTm.subst_mul, PTm.subst_monus, subst_pw_local,
    num, one, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hsh
  exact far_mode_decay_budget _ _ _ _ _ hd hsh.wk.wk

/-- High-ordinate tail quarter-budget: combining `halving_affine_shell_tail_le` with
`2^{K_tail} · W(0) ≤ Peak` and `4 · (2 A + 4 B) · Peak ≤ 2^{K_tail} · M_cl` yields
`4 · ∑_{m < S} T(m) ≤ M_cl`. -/
theorem high_ordinate_tail_budget (T W : PTm 2) (S A B xT xW Peak M_cl K_tail : PTm n)
    (hdom : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (inst2 T (var 0) (Syn.shift xT))
         ((Syn.shift A + Syn.shift B * var 0) * inst2 W (var 0) (Syn.shift xW))))
    (hhalf : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift S) ⟶
      le (two * inst2 W (succ (var 0)) (Syn.shift xW)) (inst2 W (var 0) (Syn.shift xW))))
    (hdec : Γ ⊢[PRAAx] le (pw two K_tail * inst2 W zero xW) Peak)
    (hscale : Γ ⊢[PRAAx] le (num 4 * (two * A + num 4 * B) * Peak) (pw two K_tail * M_cl)) :
    Γ ⊢[PRAAx] le (num 4 * ap2 (sumF T) S xT) M_cl := by
  have htail := halving_affine_shell_tail_le T W S A B xT xW hdom hhalf
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two K_tail)
  ipra_le 4 * 𝔞 (pw two K_tail) * sl htail + 4 * (2 * 𝔞 A + 4 * 𝔞 B) * sl hdec + sl hscale

/-- Combine the four quarter-budgets into the exact `hbudget` premise of
`GaussianClusterPrimeExcess.explicit_formula_unramified_prime_lower`. -/
theorem combined_cluster_error_budget (B_target E_far M E_tail E_ram E_higher M_cl : PTm n)
    (hB : Γ ⊢[PRAAx] le (num 4 * B_target) M_cl)
    (hfar : Γ ⊢[PRAAx] le (num 4 * E_far * monus M one) M_cl)
    (htail : Γ ⊢[PRAAx] le (num 4 * E_tail) M_cl)
    (hrem : Γ ⊢[PRAAx] le (num 4 * (E_ram + E_higher)) M_cl) :
    Γ ⊢[PRAAx] le (B_target + E_far * monus M one + E_tail + E_ram + E_higher) M_cl := by
  apply Common.mul_cancel_le (Common.one_le_succ (num 3))
  ipra_le sl hB + sl hfar + sl htail + sl hrem

/-! ## Section 3: Constructive Primitive-Recursive Gaussian Schedule -/

/-- Pack the schedule parameters `(C, (H, (q, K_scale)))`. -/
def schedParams (C H q K_scale : PTm n) : PTm n := pairT C (pairT H (pairT q K_scale))

/-- Log-scale chosen after fixing inverse radius `r`: `L(r) = 1 + 4 C r^2 K_scale`. -/
def stepLogScale (C K_scale r : PTm n) : PTm n :=
  succ (num 4 * C * r * r * K_scale)

/-- Cluster precision chosen after fixing `L(r)`:
`m(r) = 1 + clusterPrecision(q, H) + phaseDriftThreshold(C, H, L(r))`. -/
def stepPrecision (C H q K_scale r : PTm n) : PTm n :=
  succ (clusterPrecision q H + phaseDriftThreshold C H (stepLogScale C K_scale r))

/-- Next inverse radius chosen after fixing `m(r)`:
`r' = r + (1 + heightCost(C) · m(r)^2)`. -/
def nextRadius (C H q K_scale r : PTm n) : PTm n :=
  let m := stepPrecision C H q K_scale r
  r + succ (heightCost C * m * m)

private theorem subst_stepLogScale {k m : ℕ} (σ : Fin k → PTm m) (C K_scale r : PTm k) :
    Syn.subst σ (stepLogScale C K_scale r) =
      stepLogScale (Syn.subst σ C) (Syn.subst σ K_scale) (Syn.subst σ r) := by
  have h4 : Syn.subst σ (num 4) = num 4 := by
    simp only [num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  simp only [stepLogScale, ConciseIPRA.PTm.subst_succ, PTm.subst_mul, h4]

private theorem subst_stepPrecision {k m : ℕ} (σ : Fin k → PTm m) (C H q K_scale r : PTm k) :
    Syn.subst σ (stepPrecision C H q K_scale r) =
      stepPrecision (Syn.subst σ C) (Syn.subst σ H) (Syn.subst σ q)
        (Syn.subst σ K_scale) (Syn.subst σ r) := by
  simp only [stepPrecision, ConciseIPRA.PTm.subst_succ, PTm.subst_add,
    subst_clusterPrecision, subst_phaseDriftThreshold, subst_stepLogScale]

private theorem subst_nextRadius {k m : ℕ} (σ : Fin k → PTm m) (C H q K_scale r : PTm k) :
    Syn.subst σ (nextRadius C H q K_scale r) =
      nextRadius (Syn.subst σ C) (Syn.subst σ H) (Syn.subst σ q)
        (Syn.subst σ K_scale) (Syn.subst σ r) := by
  simp only [nextRadius, ConciseIPRA.PTm.subst_succ, PTm.subst_add, PTm.subst_mul,
    subst_heightCost, subst_stepPrecision]

/-- Primitive-recursive Gaussian schedule `r_0 = 1`, `r_{j+1} = nextRadius(C, H, q, K_scale, r_j)`. -/
def gaussianScheduleF : PR 2 :=
  rec2 one (nextRadius
    (fstT (var 2))
    (fstT (sndT (var 2)))
    (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2))))
    (var 1))

/-- Two-variable schedule body `(j, schedParams C H q K_scale) ↦ r_j`. -/
def gaussianScheduleBody : PTm 2 := ap2 gaussianScheduleF (var 0) (var 1)

theorem inst2_gaussianScheduleBody (j p : PTm n) :
    inst2 gaussianScheduleBody j p = ap2 gaussianScheduleF j p := by
  simp only [gaussianScheduleBody, inst2, subst_ap2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Base value of the schedule: `r_0 = 1`. -/
theorem gaussianSchedule_zero (C H q K_scale : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussianScheduleBody zero (schedParams C H q K_scale) ≐ one := by
  rw [inst2_gaussianScheduleBody]
  unfold gaussianScheduleF
  have h := rec2_zero (Γ := Γ) one
    (nextRadius
      (fstT (var 2))
      (fstT (sndT (var 2)))
      (fstT (sndT (sndT (var 2))))
      (sndT (sndT (sndT (var 2))))
      (var 1))
    (schedParams C H q K_scale)
  simpa only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h

/-- Successor recurrence of the schedule: `r_{j+1} = nextRadius(C, H, q, K_scale, r_j)`. -/
theorem gaussianSchedule_succ (C H q K_scale j : PTm n) :
    let p := schedParams C H q K_scale
    Γ ⊢[PRAAx] inst2 gaussianScheduleBody (succ j) p ≐
      nextRadius C H q K_scale (inst2 gaussianScheduleBody j p) := by
  intro p
  rw [inst2_gaussianScheduleBody, inst2_gaussianScheduleBody]
  have h := rec2_succ (Γ := Γ) one
    (nextRadius
      (fstT (var 2))
      (fstT (sndT (var 2)))
      (fstT (sndT (sndT (var 2))))
      (sndT (sndT (sndT (var 2))))
      (var 1)) j p
  rw [subst_nextRadius] at h
  simp only [subst_fstT, subst_sndT, Syn.subst_var] at h
  have hC : Γ ⊢[PRAAx] fstT p ≐ C := fst_pair C _
  have hS1 : Γ ⊢[PRAAx] sndT p ≐ pairT H (pairT q K_scale) := snd_pair C _
  have hH : Γ ⊢[PRAAx] fstT (sndT p) ≐ H := (congrFst hS1).eqTrans (fst_pair H _)
  have hS2 : Γ ⊢[PRAAx] sndT (sndT p) ≐ pairT q K_scale := (congrSnd hS1).eqTrans (snd_pair H _)
  have hq : Γ ⊢[PRAAx] fstT (sndT (sndT p)) ≐ q := (congrFst hS2).eqTrans (fst_pair q K_scale)
  have hK : Γ ⊢[PRAAx] sndT (sndT (sndT p)) ≐ K_scale := (congrSnd hS2).eqTrans (snd_pair q K_scale)
  let r := ap2 gaussianScheduleF j p
  have hL : Γ ⊢[PRAAx] stepLogScale (fstT p) (sndT (sndT (sndT p))) r ≐
      stepLogScale C K_scale r := by
    unfold stepLogScale
    exact congrSucc (congrMul (congrMul (congrMul (congrMul (.eqRefl _) hC) (.eqRefl _)) (.eqRefl _)) hK)
  have hη : Γ ⊢[PRAAx] intervalEtaDen (fstT (sndT (sndT p))) (fstT (sndT p)) ≐
      intervalEtaDen q H := by
    unfold intervalEtaDen periodCount periodBound
    have hpC : Γ ⊢[PRAAx] fstT (sndT p) * fstT (sndT (sndT p)) ≐ H * q := congrMul hH hq
    exact congrMul (congrMul (.eqRefl _) hpC)
      (congrMul (congrAp2 powF hpC hq) (congrAp2 powF hpC hq))
  have hcp : Γ ⊢[PRAAx] clusterPrecision (fstT (sndT (sndT p))) (fstT (sndT p)) ≐
      clusterPrecision q H := by
    unfold clusterPrecision
    exact congrMul (congrMul (.eqRefl _) hη) (congrMul (congrMul hq hq) hq)
  have hpd : Γ ⊢[PRAAx]
      phaseDriftThreshold (fstT p) (fstT (sndT p)) (stepLogScale (fstT p) (sndT (sndT (sndT p))) r) ≐
      phaseDriftThreshold C H (stepLogScale C K_scale r) := by
    unfold phaseDriftThreshold
    exact congrMul (congrMul (.eqRefl _) hL) (congrAdd (congrAdd (congrMul (.eqRefl _) hC) hH) (.eqRefl _))
  have hm : Γ ⊢[PRAAx]
      stepPrecision (fstT p) (fstT (sndT p)) (fstT (sndT (sndT p))) (sndT (sndT (sndT p))) r ≐
      stepPrecision C H q K_scale r := by
    unfold stepPrecision
    exact congrSucc (congrAdd hcp hpd)
  have hhc : Γ ⊢[PRAAx] heightCost (fstT p) ≐ heightCost C := by
    unfold heightCost
    exact congrAdd (congrMul (.eqRefl _) hC) (.eqRefl _)
  have hstep : Γ ⊢[PRAAx]
      nextRadius (fstT p) (fstT (sndT p)) (fstT (sndT (sndT p))) (sndT (sndT (sndT p))) r ≐
      nextRadius C H q K_scale r := by
    unfold nextRadius
    exact congrAdd (.eqRefl _) (congrSucc (congrMul (congrMul hhc hm) hm))
  exact h.eqTrans hstep

/-- Every entry of the Gaussian schedule satisfies `1 ≤ r_j`. -/
theorem gaussianSchedule_one_le (C H q K_scale j : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 gaussianScheduleBody j (schedParams C H q K_scale)) := by
  let p := schedParams C H q K_scale
  let P : Fm PTm (n + 1) := le one (inst2 gaussianScheduleBody (var 0) (Syn.shift p))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst j) := by
    refine qfIndUpTo j (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      have hsub : Syn.subst (Syn.inst zero) (inst2 gaussianScheduleBody (var 0) (Syn.shift p)) =
          inst2 gaussianScheduleBody zero p := by
        simp only [inst2_gaussianScheduleBody, subst_ap2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
      rw [hsub]
      exact le_congr (.eqRefl one) (gaussianSchedule_zero C H q K_scale).eqSymm (le_refl one)
    · simp only [P, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      have hsub : Syn.subst (Syn.repl (succ (var 0))) (inst2 gaussianScheduleBody (var 0) (Syn.shift p)) =
          inst2 gaussianScheduleBody (succ (var 0)) (Syn.shift p) := by
        simp only [inst2_gaussianScheduleBody, subst_ap2, Syn.subst_var, Syn.repl_zero,
          subst_repl_shift]
      rw [hsub]
      have hsh : Syn.shift p = schedParams (Syn.shift C) (Syn.shift H) (Syn.shift q) (Syn.shift K_scale) := by
        simp only [p, schedParams, shift_pairT]
      rw [hsh]
      let Δ : List (Fm PTm (n + 1)) :=
        lt (var 0) (Syn.shift j) ::
        le (succ zero) (inst2 gaussianScheduleBody (var 0) (schedParams (Syn.shift C) (Syn.shift H) (Syn.shift q) (Syn.shift K_scale))) ::
        Γ.map Fm.shift
      have hs := gaussianSchedule_succ (Γ := Δ) (Syn.shift C) (Syn.shift H) (Syn.shift q)
        (Syn.shift K_scale) (var 0)
      exact le_congr (.eqRefl (succ zero)) hs.eqSymm (le_trans Prf.hyp1 (le_add_right _ _))
  have hsub : Syn.subst (Syn.inst j) (inst2 gaussianScheduleBody (var 0) (Syn.shift p)) =
      inst2 gaussianScheduleBody j p := by
    simp only [inst2_gaussianScheduleBody, subst_ap2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
  simpa only [P, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, hsub] using main

/-- The constructive Gaussian schedule is unconditionally nondecreasing over every horizon `T`. -/
theorem gaussianSchedule_increasing (C H q K_scale T : PTm n) :
    Γ ⊢[PRAAx] increasing gaussianScheduleBody T (schedParams C H q K_scale) := by
  unfold increasing
  refine .allI (.impI ?_)
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] _
  have hsh : Syn.shift (schedParams C H q K_scale) =
      schedParams (Syn.shift C) (Syn.shift H) (Syn.shift q) (Syn.shift K_scale) := by
    simp only [schedParams, shift_pairT]
  rw [hsh]
  have hs := gaussianSchedule_succ (Γ := Δ) (Syn.shift C) (Syn.shift H) (Syn.shift q)
    (Syn.shift K_scale) (var 0)
  exact le_congr (.eqRefl _) hs.eqSymm (le_add_right _ _)

/-- **All Five Step Guarantees of the Constructive Gaussian Schedule**: at every step `j`,
`r = r_j`, `s = r_{j+1}`, `L = stepLogScale(C, K_scale, r)`, and
`m = stepPrecision(C, H, q, K_scale, r)` satisfy:
1. `1 ≤ r`, `1 ≤ m`, `1 ≤ L`,
2. `4 C r^2 K_scale ≤ L`,
3. `clusterPrecision(q, H) ≤ m`,
4. `phaseDriftThreshold(C, H, L) ≤ C · m`,
5. `heightCost(C) · m^2 ≤ s`. -/
theorem gaussianSchedule_step_bounds (C H q K_scale j : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) :
    let p := schedParams C H q K_scale
    let r := inst2 gaussianScheduleBody j p
    let s := inst2 gaussianScheduleBody (succ j) p
    let L := stepLogScale C K_scale r
    let m := stepPrecision C H q K_scale r
    Γ ⊢[PRAAx] (le one r ⋏ le one m ⋏ le one L) ⋏
      le (num 4 * C * r * r * K_scale) L ⋏
      le (clusterPrecision q H) m ⋏
      le (phaseDriftThreshold C H L) (C * m) ⋏
      le (heightCost C * m * m) s := by
  intro p r s L m
  have hr1 : Γ ⊢[PRAAx] le one r := gaussianSchedule_one_le C H q K_scale j
  have hm1 : Γ ⊢[PRAAx] le one m := Common.one_le_succ _
  have hL1 : Γ ⊢[PRAAx] le one L := Common.one_le_succ _
  have hLdom : Γ ⊢[PRAAx] le (num 4 * C * r * r * K_scale) L := le_succ_self _
  have hprec : Γ ⊢[PRAAx] le (clusterPrecision q H) m :=
    le_trans (le_add_right _ _) (le_succ_self _)
  have hdrift0 : Γ ⊢[PRAAx] le (phaseDriftThreshold C H L) m :=
    le_trans (le_add_left _ _) (le_succ_self _)
  have hdrift : Γ ⊢[PRAAx] le (phaseDriftThreshold C H L) (C * m) :=
    le_trans hdrift0 (by ipra_le 𝔞 m * sl hC)
  have hs_eq : Γ ⊢[PRAAx] s ≐ r + succ (heightCost C * m * m) :=
    gaussianSchedule_succ C H q K_scale j
  have hrad : Γ ⊢[PRAAx] le (heightCost C * m * m) s :=
    le_congr (.eqRefl _) hs_eq.eqSymm (le_trans (le_succ_self _) (le_add_left _ _))
  exact .andI (.andI hr1 (.andI hm1 hL1))
    (.andI hLdom (.andI hprec (.andI hdrift hrad)))

/-! ## Section 4: Scheduled Cluster Dichotomy and Prime-Excess Witness Endpoint -/

/-- **Scheduled Cluster Dichotomy**: running `GaussianClusterPrimeExcess.cluster` along the
constructive schedule `gaussianScheduleBody` produces a step `j_⋆ ≤ k` with parameters
`(r_⋆, L_⋆, m_⋆, s_⋆)` where every mode `i ≤ k` in any window `nearPeak C D r_⋆ V W x_⋆` either:
- has far rate gap `rateGap C D r_⋆ V W x_⋆ y_⋆ x_i y_i` (with `4 C r_⋆^2 K_scale ≤ L_⋆`), OR
- lies in the close cluster (`closePair D m_⋆ (ad x_⋆ x_i) (ad y_⋆ y_i)`), satisfies the
  interval-transform precision threshold `clusterPrecision q H ≤ m_⋆`, and satisfies the cleared
  `1/8` relative phase-drift bound at log-scale `L_⋆`. -/
theorem scheduled_cluster_dichotomy (X Y : PTm 2) (C D H q K_scale V W k xP i : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hi : Γ ⊢[PRAAx] le i k) (hw : Γ ⊢[PRAAx] le W (two * V)) :
    let p := schedParams C H q K_scale
    let a := peak X Y C D k xP
    let x := inst2 X a xP
    let y := inst2 Y a xP
    let u := inst2 X i xP
    let v := inst2 Y i xP
    let j := cluster X Y gaussianScheduleBody C D k xP p
    let r := inst2 gaussianScheduleBody j p
    let L := stepLogScale C K_scale r
    let m := stepPrecision C H q K_scale r
    (Γ ⊢[PRAAx] le x (two * D)) → (Γ ⊢[PRAAx] le u (two * D)) →
    (Γ ⊢[PRAAx] le y (H * D)) →
    (Γ ⊢[PRAAx] nearPeak C D r V W x) →
    (Γ ⊢[PRAAx]
      (rateGap C D r V W x y u v ⋏ le (num 4 * C * r * r * K_scale) L) ⋎
      ((closePair D m x u ⋏ closePair D m y v) ⋏
        le (clusterPrecision q H) m ⋏
        le (num 8 * L * ad (phaseSide C D V W x y v) (phaseSide C D V W u v y)) (C * D * D * V))) := by
  intro p a x y u v j r L m hx hu hy near
  have hinc := gaussianSchedule_increasing (Γ := Γ) C H q K_scale (succ k)
  have hbd := gaussianSchedule_step_bounds C H q K_scale j hC
  have hm1 := hbd.andE₁.andE₂.andE₁
  have hLdom := hbd.andE₂.andE₁
  have hprec := hbd.andE₂.andE₂.andE₁
  have hdrift := hbd.andE₂.andE₂.andE₂.andE₁
  have hrad := hbd.andE₂.andE₂.andE₂.andE₂
  have hsp := cluster_split X Y gaussianScheduleBody C D H V W k xP p i m
    hinc hi hm1 hw hx hu hy near hrad
  refine .orE hsp ?_ ?_
  · exact .orI₁ (.andI Prf.hyp0 hLdom.wk)
  · let Δ2 : List (Fm PTm n) :=
      ((closePair D m x u ⋏ closePair D m y v) ⋏ phaseClose C D H V W m x y u v) :: Γ
    have hphase := phase_drift_eighth (Γ := Δ2) C D H V W m x y u v L hC.wk hm1.wk
      (Prf.hyp0 : Δ2 ⊢[PRAAx] _).andE₂ hdrift.wk
    exact .orI₂ (.andI (Prf.hyp0 : Δ2 ⊢[PRAAx] _).andE₁ (.andI hprec.wk hphase))

/-- **End-to-End Scheduled Explicit-Formula Prime-Excess Witness**: combines
`combined_cluster_error_budget`, `explicit_formula_unramified_prime_lower`, and
`gaussian_cluster_prime_excess_witness` to extract an active dilation `u_⋆ < U` with
`1 ≤ η(u_⋆)` and `B_target ≤ S_unram(u_⋆)`. -/
theorem scheduled_explicit_formula_prime_excess
    (η S_unram C_ind Re_pos Re_neg : PTm 2)
    (U M a B_target xη xS z xP xN M_cl E_far E_tail E_ram E_higher : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (hB : Γ ⊢[PRAAx] le (num 4 * B_target) M_cl)
    (hfar_b : Γ ⊢[PRAAx] le (num 4 * E_far * monus M one) M_cl)
    (htail_b : Γ ⊢[PRAAx] le (num 4 * E_tail) M_cl)
    (hrem_b : Γ ⊢[PRAAx] le (num 4 * (E_ram + E_higher)) M_cl)
    (ha : Γ ⊢[PRAAx] lt a M) (h1 : Γ ⊢[PRAAx] inst2 C_ind a z ≐ one)
    (hbit : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 C_ind (var 0) (Syn.shift z)) one))
    (hcl : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ one) ⟶
      le (Syn.shift M_cl + inst2 Re_neg (var 0) (Syn.shift xN)) (inst2 Re_pos (var 0) (Syn.shift xP))))
    (hfar : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (inst2 C_ind (var 0) (Syn.shift z) ≐ zero) ⟶
      le (inst2 Re_neg (var 0) (Syn.shift xN)) (Syn.shift E_far)))
    (hexp : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le one (inst2 η (var 0) (Syn.shift xη)) ⟶
      le (ap2 (sumF Re_pos) (Syn.shift M) (Syn.shift xP))
         (inst2 S_unram (var 0) (Syn.shift xS) +
          Syn.shift E_ram + Syn.shift E_higher +
          ap2 (sumF Re_neg) (Syn.shift M) (Syn.shift xN) + Syn.shift E_tail))) :
    let u_s := Search.mu (lowerWitnessTest η S_unram) U (pairT B_target (pairT xη xS))
    Γ ⊢[PRAAx] lt u_s U ⋏ le one (inst2 η u_s xη) ⋏ le B_target (inst2 S_unram u_s xS) := by
  have hbudget := combined_cluster_error_budget B_target E_far M E_tail E_ram E_higher M_cl
    hB hfar_b htail_b hrem_b
  have hspec0 := GaussianClusterPrimeExcess.cluster_spectral_nonempty_lower
    M a C_ind Re_pos Re_neg z xP xN M_cl E_far ha h1 hbit hcl hfar
  refine gaussian_cluster_prime_excess_witness η S_unram U B_target xη xS hpos (.allI (.impI (.impI ?_)))
  let Δ : List (Fm PTm (n + 1)) :=
    le one (inst2 η (var 0) (Syn.shift xη)) :: lt (var 0) (Syn.shift U) :: Γ.map Fm.shift
  have hspec : Δ ⊢[PRAAx]
      le (Syn.shift M_cl + ap2 (sumF Re_neg) (Syn.shift M) (Syn.shift xN))
         (ap2 (sumF Re_pos) (Syn.shift M) (Syn.shift xP) + Syn.shift E_far * monus (Syn.shift M) one) := by
    have hsh : Δ ⊢[PRAAx] _ := hspec0.shift.wk.wk
    simpa only [Fm.shift, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap2,
      one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using hsh
  have hb_s : Δ ⊢[PRAAx]
      le (Syn.shift B_target + Syn.shift E_far * monus (Syn.shift M) one +
          Syn.shift E_tail + Syn.shift E_ram + Syn.shift E_higher) (Syn.shift M_cl) := by
    have hsh : Δ ⊢[PRAAx] _ := hbudget.shift.wk.wk
    simpa only [Fm.shift, subst_le, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
      one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift] using hsh
  have hex_i : Δ ⊢[PRAAx]
      le (ap2 (sumF Re_pos) (Syn.shift M) (Syn.shift xP))
         (inst2 S_unram (var 0) (Syn.shift xS) +
          Syn.shift E_ram + Syn.shift E_higher +
          ap2 (sumF Re_neg) (Syn.shift M) (Syn.shift xN) + Syn.shift E_tail) :=
    ((hexp.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp1).impE Prf.hyp0
  ipra_le sl hspec + sl hex_i + sl hb_s

end LeanProofs.IPRA.AnalyticNumberTheory.GaussianTailAndScheduleBudget
