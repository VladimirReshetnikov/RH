import IPRADerivations.AnalyticNumberTheory.Riemann.AggregateReading
import IPRADerivations.Core.CommonLemmas

/-!
# Order and extension properties of running bounded aggregates

General comparison and truncation/extension properties for the packet compiler's running bounded
sum `aggAt .total` (`Riemann/AggregateReading`):

* `agg_le_agg`: termwise comparison `∀ j < J, body₁(j) ≤ body₂(j)` implies
  `aggAt .total b₁ J w₁ ≤ aggAt .total b₂ J w₂`.
* `agg_extend`: if every term from `g` onward vanishes, `aggAt .total b J w = aggAt .total b g w`
  for any `g ≤ J`.
* `agg_mono`: monotonicity in the summation bound, `aggAt .total b g w ≤ aggAt .total b J w`
  for `g ≤ J`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Termwise comparison of two running sums, the terms compared at a fresh counter below `J`. -/
theorem agg_le_agg {ctx ctx' : List String} {nm nm' : String} (b : E (nm :: ctx)) (b' : E (nm' :: ctx'))
    (w : Fin ctx.length → PTm k) (w' : Fin ctx'.length → PTm k) (J : PTm k)
    {ws : Fin ctx.length → PTm (k + 1)} {ws' : Fin ctx'.length → PTm (k + 1)}
    (hws : (fun i => Syn.shift (w i)) = ws) (hws' : (fun i => Syn.shift (w' i)) = ws')
    (h : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift J) ⟶
      le (bodyAt b (var 0) ws) (bodyAt b' (var 0) ws')) :
    Γ ⊢[PRAAx] le (aggAt .total b J w) (aggAt .total b' J w') := by
  subst hws hws'
  let P : Fm PTm (k + 1) := le (aggAt .total b (var 0) (fun i => Syn.shift (w i)))
    (aggAt .total b' (var 0) (fun i => Syn.shift (w' i)))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact le_congr (agg_zero_total _ _).eqSymm (agg_zero_total _ _).eqSymm (le_refl zero)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    exact .impI (le_congr (agg_sum_succ _ _ _).eqSymm (agg_sum_succ _ _ _).eqSymm
      (Common.add_le_add Prf.hyp1 (.impE h.wk.wk Prf.hyp0)))
  have hJ := qfIndUpTo (P := P) J (le_QF _ _) base step
  simpa only [P, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hJ

/-- Terms vanishing from `g` on leave the running sum at its value at `g`. -/
theorem agg_extend {ctx : List String} {nm : String} (b : E (nm :: ctx)) (w : Fin ctx.length → PTm k)
    (g : PTm k) {J : PTm k} (hgJ : Γ ⊢[PRAAx] le g J) {ws : Fin ctx.length → PTm (k + 1)}
    (hws : (fun i => Syn.shift (w i)) = ws)
    (h : Γ.map Fm.shift ⊢[PRAAx] bodyAt b (Syn.shift g + var 0) ws ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total b J w ≐ aggAt .total b g w := by
  subst hws
  let P : Fm PTm (k + 1) := aggAt .total b (Syn.shift g + var 0) (fun i => Syn.shift (w i)) ≐
    aggAt .total b (Syn.shift g) (fun i => Syn.shift (w i))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact aggAt_bound_congr .total b w (add_zero g)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift (monus J g)) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    exact (aggAt_bound_congr .total b _ (add_succ _ _)).eqTrans ((agg_sum_succ b _ _).eqTrans
      ((congrAdd Prf.hyp1 h.wk.wk).eqTrans (add_zero _)))
  have hJ := qfIndUpTo (P := P) (monus J g) trivial base step
  simp only [P, Fm.subst_eq, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hJ
  exact (aggAt_bound_congr .total b w (eq_add_of_le hgJ)).eqTrans hJ

/-- Monotonicity of a non-negative running sum in its upper bound (`g ≤ J`). -/
theorem agg_mono {ctx : List String} {nm : String} (b : E (nm :: ctx))
    (w : Fin ctx.length → PTm k) {g J : PTm k} (hgJ : Γ ⊢[PRAAx] le g J) :
    Γ ⊢[PRAAx] le (aggAt .total b g w) (aggAt .total b J w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) :=
    le (aggAt .total b (Syn.shift g) ws) (aggAt .total b (Syn.shift g + var 0) ws)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, subst_le, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact le_congr (.eqRefl _) (aggAt_bound_congr .total b w (add_zero g)).eqSymm (le_refl _)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift (monus J g)) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, subst_le, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    exact .impI (le_trans Prf.hyp1
      (le_congr (.eqRefl _) ((agg_sum_succ b _ _).eqSymm.eqTrans
        (aggAt_bound_congr .total b _ (add_succ _ _).eqSymm)) (le_add_right _ _)))
  have hJ := qfIndUpTo (P := P) (monus J g) (le_QF _ _) base step
  simp only [P, ws, subst_le, subst_aggAt, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hJ
  exact le_congr (.eqRefl _) (aggAt_bound_congr .total b w (eq_add_of_le hgJ).eqSymm) hJ

#print axioms agg_le_agg
#print axioms agg_extend
#print axioms agg_mono

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann
