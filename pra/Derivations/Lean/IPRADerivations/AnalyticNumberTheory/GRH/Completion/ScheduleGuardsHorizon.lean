import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleClock
import IPRADerivations.Foundations.BackwardDemand
import IPRADerivations.Foundations.DyadicNames
import IPRADerivations.Foundations.PowerTactics

/-!
# Monotonicity and size of the backward schedule of the continuation

Notation of `ActualScheduleClock`: the demand program is `D(t,k,x) = 10·m(t,k,x)`,
`m = 4·τ(t,k,x) + k + extra(t,k,x)` (`demand cap extra`, `halfDegree`), and the degree of a germ at
the demand `p` is `deg(p) = ⌊p/5⌋ ∸ 1` (`degreeProgram`; it reads neither the stage nor the datum).
The backward array of `Foundations.BackwardDemand` is `B(0) = K`, `B(j+1) = D(N ∸ (j+1), B(j), x)`,
and the horizon demand of the stage `t` is `H(t) = B(N ∸ t)`.

Proved here, as object derivations for free terms, for every cap program `cap` and slack program
`extra`:

* `demand_ge`, `demand_self`: `10·k ≤ D(t,k,x)`, hence `k ≤ D(t,k,x)`;
* `backward_le_succ`, `final_le_backward`, `backward_mono`: `B(j) ≤ B(j+1)`, `K ≤ B(j)`, and
  `B(j) ≤ B(j')` for `j ≤ j'` (two quantifier-free inductions; no range condition on `j`);
* `final_le_horizon`: `K ≤ H(t)` for every `t` (**the horizon demands are bounded below by the final
  precision**);
* `horizon_antitone`: `H(t) ≤ H(s)` for `s ≤ t` (**the horizon demands decrease with the stage**);
* `horizon_at_step`: `H(t) = D(t, H(t+1), x)` for `t < N` (`BackwardDemand.horizon_step`), and
  `horizon_step_le`: `10·H(t+1) ≤ H(t)` for `t < N`;
* the degrees as functions of the demand: `degree_succ_quo`: `deg(k) + 1 = ⌊k/5⌋` for `5 ≤ k`;
  `degree_lower`, `degree_upper`: `5·(deg(k)+1) ≤ k ≤ 5·(deg(k)+1) + 4` for `5 ≤ k`;
  `degree_succ_demand`: `deg(D(t,k,x)) + 1 = 2·m(t,k,x)` (`ActualScheduleClock.degree_succ`),
  `degree_demand_lower`: `2·k ≤ deg(D(t,k,x)) + 1`, `degree_demand_upper`:
  `5·(deg(D(t,k,x)) + 1) = D(t,k,x)`.

Not proved here: nothing is assumed beyond the displayed order hypotheses (`5 ≤ k`, `s ≤ t`,
`t < N`). No upper bound of the demands in terms of the final precision is derived: the demand
program contains the tail `τ` and the slack, which are not bounded here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward horizon backward_zero backward_succ
  backward_index_congr horizon_step subst_backward)
open ActualScheduleClock (demand demand_at halfDegree degreeProgram degree_at degree_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The demand program -/

/-- `10·k ≤ D(t,k,x)`. -/
theorem demand_ge (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 10*k) (ap3 (demand cap extra) t k x) := by
  have hp := demand_at (Γ := Γ) cap extra t k x
  unfold halfDegree at hp
  ipra_le! with [hp]

/-- `k ≤ D(t,k,x)`. -/
theorem demand_self (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le k (ap3 (demand cap extra) t k x) := by
  have h := demand_ge (Γ := Γ) cap extra t k x
  ipra_le! with [h]

/-! ### The backward array -/

/-- `B(j) ≤ B(j+1)`. -/
theorem backward_le_succ (cap : PTm 2) (extra : PTm 3) (N K j x : PTm n) :
    Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x) (backward (demand cap extra) N K (succ j) x) :=
  le_congr (.eqRefl _) (backward_succ (demand cap extra) N K j x).eqSymm
    (demand_self cap extra (monus N (succ j)) (backward (demand cap extra) N K j x) x)

def finalLaw (D : PR 3) (N K x j : PTm n) : Fm PTm n := le K (backward D N K j x)
ipra_subst finalLaw [subst_backward]

theorem final_law_zero (D : PR 3) (N K x : PTm n) : Γ ⊢[PRAAx] finalLaw D N K x zero :=
  le_congr (.eqRefl _) (backward_zero D N K x).eqSymm (le_refl K)

theorem final_law_step (cap : PTm 2) (extra : PTm 3) (N K x j : PTm n)
    (ih : Γ ⊢[PRAAx] finalLaw (demand cap extra) N K x j) :
    Γ ⊢[PRAAx] finalLaw (demand cap extra) N K x (succ j) :=
  le_trans (show Γ ⊢[PRAAx] le K (backward (demand cap extra) N K j x) from ih)
    (backward_le_succ cap extra N K j x)

/-- `K ≤ B(j)` for every `j`. -/
theorem final_le_backward (cap : PTm 2) (extra : PTm 3) (N K j x : PTm n) :
    Γ ⊢[PRAAx] le K (backward (demand cap extra) N K j x) := by
  have all : Γ ⊢[PRAAx] .all (finalLaw (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift x)
      (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_finalLaw]
    · exact final_law_zero _ _ _ _
    · exact final_law_step cap extra _ _ _ (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] finalLaw (demand cap extra) N K x j
  ipra_simpa_inst [subst_finalLaw] using all.allE j

def monoLaw (D : PR 3) (N K x j i : PTm n) : Fm PTm n :=
  le (backward D N K j x) (backward D N K (j+i) x)
ipra_subst monoLaw [subst_backward]

theorem mono_law_zero (D : PR 3) (N K x j : PTm n) : Γ ⊢[PRAAx] monoLaw D N K x j zero :=
  le_congr (.eqRefl _) (backward_index_congr D N K x (add_zero j).eqSymm) (le_refl _)

theorem mono_law_step (cap : PTm 2) (extra : PTm 3) (N K x j i : PTm n)
    (ih : Γ ⊢[PRAAx] monoLaw (demand cap extra) N K x j i) :
    Γ ⊢[PRAAx] monoLaw (demand cap extra) N K x j (succ i) :=
  le_trans (show Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x)
      (backward (demand cap extra) N K (j+i) x) from ih)
    (le_congr (.eqRefl _) (backward_index_congr (demand cap extra) N K x (add_succ j i).eqSymm)
      (backward_le_succ cap extra N K (j+i) x))

/-- `B(j) ≤ B(j')` for `j ≤ j'`. -/
theorem backward_mono (cap : PTm 2) (extra : PTm 3) (N K x j j' : PTm n)
    (h : Γ ⊢[PRAAx] le j j') :
    Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x) (backward (demand cap extra) N K j' x) := by
  have all : Γ ⊢[PRAAx] .all (monoLaw (demand cap extra) (Syn.shift N) (Syn.shift K) (Syn.shift x)
      (Syn.shift j) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_monoLaw]
    · exact mono_law_zero _ _ _ _ _
    · exact mono_law_step cap extra _ _ _ _ (var 0) Prf.hyp0
  have at' : Γ ⊢[PRAAx] monoLaw (demand cap extra) N K x j (monus j' j) := by
    ipra_simpa_inst [subst_monoLaw] using all.allE (monus j' j)
  exact le_congr (.eqRefl _) (backward_index_congr (demand cap extra) N K x (eq_add_of_le h).eqSymm)
    (show Γ ⊢[PRAAx] le (backward (demand cap extra) N K j x)
      (backward (demand cap extra) N K (j+monus j' j) x) from at')

/-! ### The horizon demands -/

/-- **The horizon demands are at least the final precision.** -/
theorem final_le_horizon (cap : PTm 2) (extra : PTm 3) (N K t x : PTm n) :
    Γ ⊢[PRAAx] le K (horizon (demand cap extra) N K t x) := by
  unfold horizon
  exact final_le_backward cap extra N K (monus N t) x

/-- **The horizon demands decrease with the stage.** -/
theorem horizon_antitone (cap : PTm 2) (extra : PTm 3) (N K x s t : PTm n)
    (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (horizon (demand cap extra) N K t x) (horizon (demand cap extra) N K s x) := by
  unfold horizon
  exact backward_mono cap extra N K x (monus N t) (monus N s) (Foundations.DyadicNames.monus_anti h)

/-- `H(t) = D(t, H(t+1), x)` for `t < N`. -/
theorem horizon_at_step (D : PR 3) (N K t x : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] horizon D N K t x ≐ ap3 D t (horizon D N K (succ t) x) x :=
  horizon_step D N K t x ht

/-- `10·H(t+1) ≤ H(t)` for `t < N`. -/
theorem horizon_step_le (cap : PTm 2) (extra : PTm 3) (N K t x : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] le (num 10*horizon (demand cap extra) N K (succ t) x)
      (horizon (demand cap extra) N K t x) :=
  le_congr (.eqRefl _) (horizon_step (demand cap extra) N K t x ht).eqSymm
    (demand_ge cap extra t (horizon (demand cap extra) N K (succ t) x) x)

/-! ### The degrees as functions of the demand -/

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

/-- `deg(k) + 1 = ⌊k/5⌋` for `5 ≤ k`. -/
theorem degree_succ_quo (t k x : PTm n) (hk : Γ ⊢[PRAAx] le (num 5) k) :
    Γ ⊢[PRAAx] succ (inst3 degreeProgram t k x) ≐ quo k (num 5) := by
  rw [degree_at]
  have pos : Γ ⊢[PRAAx] le one (quo k (num 5)) :=
    Division.le_quo_of_mul_le five_succ (by ipra_le! with [hk])
  exact (Common.pos_of_one_le pos).eqSymm

/-- `5·(deg(k)+1) ≤ k` for `5 ≤ k`. -/
theorem degree_lower (t k x : PTm n) (hk : Γ ⊢[PRAAx] le (num 5) k) :
    Γ ⊢[PRAAx] le (num 5*succ (inst3 degreeProgram t k x)) k :=
  ActualScheduleClock.final_payment t k x hk

/-- `k ≤ 5·(deg(k)+1) + 4` for `5 ≤ k`. -/
theorem degree_upper (t k x : PTm n) (hk : Γ ⊢[PRAAx] le (num 5) k) :
    Γ ⊢[PRAAx] le k (num 5*succ (inst3 degreeProgram t k x)+num 4) := by
  have e := degree_succ_quo (Γ := Γ) t k x hk
  have h : Γ ⊢[PRAAx] lt k (num 5*succ (quo k (num 5))) := Division.lt_mul_succ_quo five_succ
  have h' : Γ ⊢[PRAAx] le k (num 5*quo k (num 5)+num 4) := by ipra_le! with [h]
  exact le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _)) h'

/-- A lower bound `5·m ≤ k` of the demand is a lower bound `m ≤ deg(k)+1` of the degree. -/
theorem degree_floor (t k x m : PTm n) (hk : Γ ⊢[PRAAx] le (num 5) k)
    (hm : Γ ⊢[PRAAx] le (num 5*m) k) :
    Γ ⊢[PRAAx] le m (succ (inst3 degreeProgram t k x)) :=
  le_congr (.eqRefl _) (degree_succ_quo t k x hk).eqSymm (Division.le_quo_of_mul_le five_succ hm)

/-- `deg(D(t,k,x)) + 1 = 2·m(t,k,x)`. -/
theorem degree_succ_demand (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) ≐
      two*halfDegree cap extra t k x :=
  degree_succ cap extra t k x

/-- `2·k ≤ deg(D(t,k,x)) + 1`. -/
theorem degree_demand_lower (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (two*k) (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)) := by
  have hd := degree_succ (Γ := Γ) cap extra t k x
  have hk : Γ ⊢[PRAAx] le (two*k) (two*halfDegree cap extra t k x) := by
    unfold halfDegree
    ipra_le!
  exact le_congr (.eqRefl _) hd.eqSymm hk

/-- `5·(deg(D(t,k,x)) + 1) = D(t,k,x)`. -/
theorem degree_demand_upper (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] num 5*succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) ≐
      ap3 (demand cap extra) t k x :=
  (congrMul (.eqRefl _) (degree_succ cap extra t k x)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] num 5*(two*halfDegree cap extra t k x) ≐
        num 10*halfDegree cap extra t k x).eqTrans (demand_at cap extra t k x).eqSymm)

#print axioms final_le_horizon
#print axioms horizon_antitone
#print axioms horizon_step_le
#print axioms degree_upper
#print axioms degree_floor
#print axioms degree_demand_lower
#print axioms degree_demand_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsHorizon
