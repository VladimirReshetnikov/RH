import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepLower
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.BinderTactics

/-!
# Propagation of a margin along a mesh: the induction

Let `F`, `μ`, `δ` be programs of an index `i` and a datum `x` (terms in two variables, `0 = i`,
`1 = x`): `F(i, x)` a Gaussian rational (the value at the `i`-th mesh point), `μ(i, x)/δ(i, x)` the
margin claimed there. `marginAt F μ δ i x` is

    `|F(i, x)| ≥ μ(i, x)/δ(i, x)`                 (`GaussianRationalLowerBounds.lower`).

The step of the propagation is allowed to use the margins at ALL earlier points:

    `stepSchema F μ δ N x`:  for every `i < N`, if `marginAt` holds at every `j ≤ i`
                              (`allBelow F μ δ i x`), then it holds at `i + 1`.

* `propagation`: `marginAt` at `0` and `stepSchema` give `allBelow F μ δ N x`: the margin at every
  `j ≤ N`;
* `propagation_last`: the margin at `N`.

iPRA has induction for quantifier-free formulas only. `marginAt` is an inequality `a ≤ b`, that is
the equation `a ∸ b = 0`; "the margin holds at every `j ≤ i`" is therefore the quantifier-free
equation `Σ_{j ≤ i} (a_j ∸ b_j) = 0` (`violation`, the device of `Foundations/StrongInduction`), and
the induction is on that equation, in the context of the hypotheses.

Not proved here: nothing about tables. The step is a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepInduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (squaredTolerance qnormSq)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|F(i, x)| ≥ μ(i, x)/δ(i, x)`. -/
def marginAt (F μ δ : PTm 2) (i x : PTm n) : Fm PTm n :=
  lower (inst2 F i x) (inst2 μ i x) (inst2 δ i x)
ipra_subst marginAt

/-- The term that vanishes exactly when the margin holds, in the variables `(i, x)`. -/
def violation (F μ δ : PTm 2) : PTm 2 :=
  monus (RationalArgmin.left (squaredTolerance μ δ) (qnormSq F))
    (RationalArgmin.left (qnormSq F) (squaredTolerance μ δ))

theorem violation_formula (F μ δ : PTm 2) :
    ((violation F μ δ ≐ zero : Fm PTm 2)) = lower F μ δ := rfl

theorem violation_at (F μ δ : PTm 2) (i x : PTm n) :
    (inst2 (violation F μ δ) i x ≐ zero) = marginAt F μ δ i x := by
  have e := congrArg (fun φ : Fm PTm 2 => φ.subst ![i, x]) (violation_formula F μ δ)
  simpa only [Fm.subst_eq, subst_lower, inst2, marginAt, ConciseIPRA.PTm.subst_zero] using e

theorem margin_of_violation (F μ δ : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] inst2 (violation F μ δ) i x ≐ zero) : Γ ⊢[PRAAx] marginAt F μ δ i x := by
  rw [← violation_at]; exact h

theorem violation_of_margin (F μ δ : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] marginAt F μ δ i x) : Γ ⊢[PRAAx] inst2 (violation F μ δ) i x ≐ zero := by
  rw [violation_at]; exact h

/-- The margin at every `j ≤ i`. -/
def allBelow (F μ δ : PTm 2) (i x : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift i) ⟶ marginAt F μ δ (var 0) (Syn.shift x))
ipra_subst allBelow [Syn.subst_shift, Syn.shift_subst]

theorem all_below_at (F μ δ : PTm 2) (i x j : PTm n) (h : Γ ⊢[PRAAx] allBelow F μ δ i x)
    (hj : Γ ⊢[PRAAx] le j i) : Γ ⊢[PRAAx] marginAt F μ δ j x := by
  ipra_elim h at j with [hj] using [allBelow]

/-- For every `i < N`: the margins at all `j ≤ i` give the margin at `i + 1`. -/
def stepSchema (F μ δ : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ allBelow F μ δ (var 0) (Syn.shift x) ⟶
    marginAt F μ δ (succ (var 0)) (Syn.shift x))
ipra_subst stepSchema [Syn.subst_shift, Syn.shift_subst]

theorem step_at (F μ δ : PTm 2) (N x i : PTm n) (h : Γ ⊢[PRAAx] stepSchema F μ δ N x)
    (hi : Γ ⊢[PRAAx] lt i N) (below : Γ ⊢[PRAAx] allBelow F μ δ i x) :
    Γ ⊢[PRAAx] marginAt F μ δ (succ i) x := by
  ipra_elim h at i with [hi, below] using [stepSchema]

/-- A vanishing sum of violations through `i` is the margin at every `j ≤ i`. -/
theorem all_below_of_sum (F μ δ : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] ap2 (sumF (violation F μ δ)) (succ i) x ≐ zero) :
    Γ ⊢[PRAAx] allBelow F μ δ i x := by
  unfold allBelow
  ipra_enter [hle] with [h] using [subst_ap2]
  exact margin_of_violation _ _ _ _ _ (sum_zero_elim _ h (Order.lt_succ_of_le hle))

/-- The sum of the violations through `N` vanishes. -/
theorem sums_vanish (F μ δ : PTm 2) (N x : PTm n)
    (start : Γ ⊢[PRAAx] marginAt F μ δ zero x) (step : Γ ⊢[PRAAx] stepSchema F μ δ N x) :
    Γ ⊢[PRAAx] ap2 (sumF (violation F μ δ)) (succ N) x ≐ zero := by
  ipra_qfind_upto N with
    (ap2 (sumF (violation F μ δ)) (succ (var 0)) (Syn.shift x) ≐ zero) [subst_ap2]
  · exact (sum_singleton _ x).eqTrans (violation_of_margin _ _ _ _ _ start)
  · ipra_step [ih, hlt] with [step] using [subst_ap2]
    exact (sum_succ' _ _ _).eqTrans
      ((congrAdd ih (violation_of_margin _ _ _ _ _
        (step_at _ _ _ _ _ (var 0) step hlt (all_below_of_sum _ _ _ _ _ ih)))).eqTrans
        (add_zero _))

/-- **Propagation.** The margin at `0` and the step schema give the margin at every `j ≤ N`. -/
theorem propagation (F μ δ : PTm 2) (N x : PTm n)
    (start : Γ ⊢[PRAAx] marginAt F μ δ zero x) (step : Γ ⊢[PRAAx] stepSchema F μ δ N x) :
    Γ ⊢[PRAAx] allBelow F μ δ N x :=
  all_below_of_sum F μ δ N x (sums_vanish F μ δ N x start step)

/-- **Propagation, the last point.** -/
theorem propagation_last (F μ δ : PTm 2) (N x : PTm n)
    (start : Γ ⊢[PRAAx] marginAt F μ δ zero x) (step : Γ ⊢[PRAAx] stepSchema F μ δ N x) :
    Γ ⊢[PRAAx] marginAt F μ δ N x :=
  margin_of_violation F μ δ N x (sum_zero_elim_last _ (sums_vanish F μ δ N x start step))

#print axioms propagation
#print axioms propagation_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepInduction
