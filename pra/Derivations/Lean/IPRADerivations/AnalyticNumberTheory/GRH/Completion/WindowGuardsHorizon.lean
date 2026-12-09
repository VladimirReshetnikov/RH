import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogPole

/-!
# The demands of the slack schedule: bounds over the whole schedule and the order guard

Notation as in `ActualScheduleClock` and `SlackScheduleProgram`. `D = demand cap extra` is the demand
program of the schedule, `k_t = horizon D T P (t+1) x` the demand of the stage `t+1` (the demand read
by the stage `t`), `H₀ = horizon D T P 0 x` the demand of the stage `0`, `τ_t = tail cap t k_t x`,
`R_t = taylorRadius cap g t k_t x = 32 τ_t + k_t + 2c` (`c = shiftCeil g x`),
`d'_t = ⌊k_t/5⌋ ∸ 1` the degree of the stage `t+1`, `s_t = nodePrecision ℓ k_t d'_t x =
(k_t+3) + (d'_t+1) + ℓ(x)` and `d_t` the degree of the stage `t`. Proved here, as object derivations
for free terms:

* `demand_ge`: `k ≤ D(t,k,x)` (the demand of a stage is at least the demand it serves);
* `backward_mono`: the backward array of `D` is nondecreasing in its offset; hence
  `horizon_le_top`: `horizon D T P t x ≤ H₀` and `horizon_ge_final`: `P ≤ horizon D T P t x` for
  every `t`;
* `radius_le_top`: for `t < T`, `R_t ≤ H₀ + 2c` (`32 τ_t + k_t ≤ D(t,k_t,x) = horizon D T P t x`,
  `ActualScheduleClock.demand_lower`);
* `precision_le_top`: `k ≤ H` gives `s ≤ 2H + ℓ(x) + 4` for the node precision at the demand `k`;
* `order_guard`: on the slack program `taylorSlack cap g ℓ`, for every demand `k ≥ 45`,

    `16 (R + 2) + (s + 5) + 1 ≤ d + 1`,

  the order guard of `WindowLogNode.nodeGuard` at `U = R + 1` and the precision `s + 1`, i.e. the
  order guard required by `WindowLogPole.window_stage_pole_contradiction`. On the schedule
  `d + 1 = 2m` with `m = 256 τ + 9 k + 16 c + ℓ(x) + 3` and `s = k + d' + ℓ(x) + 4`, so the guard
  reduces to `d' + 36 ≤ k + ℓ(x)` (the slack of `order_gap` is `k + ℓ(x) + 1 - 2d'`), which holds as
  soon as `k ≥ 45` (`d' ≤ ⌊k/5⌋`). No change of the slack program is needed: on the schedule every
  demand is at least the final demand `P` (`horizon_ge_final`), and the hypothesis `final` of the
  pole contradiction gives `P ≥ 260`.

Not proved here: nothing is assumed; the module has no hypotheses beyond `t < T` and `k ≥ 45` where
stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward horizon backward_succ backward_zero
  backward_index_congr horizon_step subst_backward)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open ActualScheduleClock (demand demand_at halfDegree tail degreeProgram degree_at degree_succ demand_lower)
open SlackScheduleProgram (taylorSlack taylor_slack_at taylorRadius nodePrecision slackOffset shiftCeil)
open ChartRecentringGuard (capAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Monotonicity of the backward demands -/

/-- The demand of a stage is at least the demand it serves: `k ≤ D(t,k,x)`. -/
theorem demand_ge (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le k (ap3 (demand cap extra) t k x) := by
  have hp := demand_at (Γ := Γ) cap extra t k x
  unfold halfDegree at hp
  ipra_le 40*𝔞 (tail cap t k x)+9*𝔞 k+10*𝔞 (inst3 extra t k x) with natEq hp

/-- One backward step does not lower the demand. -/
theorem backward_step_le (cap : PTm 2) (extra : PTm 3) (N K j x : PTm n) :
    Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x) (backward (demand cap extra) N K (succ j) x) :=
  le_congr (.eqRefl _) (backward_succ _ N K j x).eqSymm (demand_ge cap extra _ _ x)

/-- `backward j ≤ backward (j + i)`. -/
theorem backward_add (cap : PTm 2) (extra : PTm 3) (N K j x i : PTm n) :
    Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x) (backward (demand cap extra) N K (j+i) x) := by
  let P : Fm PTm (n+1) :=
    le (backward (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift j) (Syn.shift x))
      (backward (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift j+var 0) (Syn.shift x))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_le, subst_backward, LeanProofs.IPRA.PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact le_congr (.eqRefl _) (backward_index_congr _ N K x (add_zero j).eqSymm) (le_refl _)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift i) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, subst_le, subst_backward, LeanProofs.IPRA.PTm.subst_add, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift i) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        le (backward (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift j) (Syn.shift x))
          (backward (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift j+var 0) (Syn.shift x)) := Prf.hyp1
    exact le_trans ih (le_congr (.eqRefl _) (backward_index_congr _ _ _ _ (add_succ _ _).eqSymm)
      (backward_step_le cap extra _ _ _ _))
  have h := qfIndUpTo (P := P) i (le_QF _ _) base step
  simpa only [P, subst_le, subst_backward, LeanProofs.IPRA.PTm.subst_add, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using h

/-- The backward array is nondecreasing in its offset. -/
theorem backward_mono (cap : PTm 2) (extra : PTm 3) (N K x : PTm n) {j j' : PTm n}
    (h : Γ ⊢[PRAAx] le j j') :
    Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x) (backward (demand cap extra) N K j' x) :=
  le_congr (.eqRefl _) (backward_index_congr _ N K x (eq_add_of_le h).eqSymm)
    (backward_add cap extra N K j x (monus j' j))

/-- Every demand of the schedule is at most the demand `H₀` of the stage `0`. -/
theorem horizon_le_top (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n) :
    Γ ⊢[PRAAx] le (horizon (demand cap extra) T P t x) (horizon (demand cap extra) T P zero x) := by
  unfold horizon
  exact backward_mono cap extra T P x (le_congr (.eqRefl _) (monus_zero T).eqSymm (Common.monus_le_self T t))

/-- Every demand of the schedule is at least the final demand `P`. -/
theorem horizon_ge_final (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n) :
    Γ ⊢[PRAAx] le P (horizon (demand cap extra) T P t x) := by
  unfold horizon
  exact le_congr (backward_zero _ T P x) (.eqRefl _) (backward_mono cap extra T P x (zero_le _))

/-! ### The radius and the precision over the schedule -/

/-- For `t < T`: `R_t ≤ H₀ + 2c`. -/
theorem radius_le_top (cap : PTm 2) (extra : PTm 3) (g : Grid) (t T P x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T) :
    Γ ⊢[PRAAx] le (taylorRadius cap g t (horizon (demand cap extra) T P (succ t) x) x)
      (horizon (demand cap extra) T P zero x+two*shiftCeil g x) := by
  have hl := demand_lower (Γ := Γ) cap extra t (horizon (demand cap extra) T P (succ t) x) x
  have hs := horizon_step (Γ := Γ) (demand cap extra) T P t x ht
  have htop := horizon_le_top (Γ := Γ) cap extra T P t x
  unfold taylorRadius
  exact add_le_add_right _ (le_trans (le_congr (.eqRefl _) hs.eqSymm hl) htop)

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

private theorem succ_pred_le (q : PTm n) : Γ ⊢[PRAAx] le (succ (pred q)) (succ q) := by
  refine .orE (zero_or_succ q) ?_ ?_
  · have h : ((q ≐ zero) :: Γ) ⊢[PRAAx] q ≐ zero := Prf.hyp0
    exact le_congr (congrSucc ((congrPred h).eqTrans pred_zero)).eqSymm (congrSucc h).eqSymm (le_refl (succ zero))
  · exact le_congr Prf.hyp0 (.eqRefl _) (le_succ_self q)

/-- `k ≤ H` gives `s ≤ 2H + ℓ(x) + 4` for `s = (k+3) + (d'+1) + ℓ(x)`, `d' = ⌊k/5⌋ ∸ 1`. -/
theorem precision_le_top (ℓ : PTm 1) (t k H x : PTm n) (hk : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] le (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) (two*H+capAt ℓ x+num 4) := by
  have ha := succ_pred_le (Γ := Γ) (quo k (num 5))
  have hb := Division.mul_quo_le (Γ := Γ) (x := k) five_succ
  rw [degree_at]
  unfold nodePrecision
  ipra_le 2*sl hk+sl hb+4*𝔞 (quo k (num 5))+sl ha

/-! ### The order guard -/

/-- On the slack program, for every demand `k ≥ 45`: `16 (R + 2) + (s + 5) + 1 ≤ d + 1`. -/
theorem order_guard (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 45) k) :
    Γ ⊢[PRAAx] le (num 16*(taylorRadius cap g t k x+one+one)+
        succ (succ (succ (succ (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)))))+one)
      (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)) := by
  have hd := degree_succ (Γ := Γ) cap (taylorSlack cap g ℓ) t k x
  unfold halfDegree at hd
  rw [taylor_slack_at] at hd
  unfold slackOffset at hd
  have ha := succ_pred_le (Γ := Γ) (quo k (num 5))
  have hb := Division.mul_quo_le (Γ := Γ) (x := k) five_succ
  have h9 : Γ ⊢[PRAAx] le (num 9) (quo k (num 5)) :=
    Division.le_quo_of_mul_le five_succ (le_congr (by ipra_ring) (.eqRefl _) hk)
  rw [degree_at (succ t) k x]
  unfold taylorRadius nodePrecision
  ipra_le sl ha+sl hb+4*sl h9+𝔞 (capAt ℓ x) with natEq hd

#print axioms horizon_le_top
#print axioms horizon_ge_final
#print axioms radius_le_top
#print axioms precision_le_top
#print axioms order_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsHorizon
