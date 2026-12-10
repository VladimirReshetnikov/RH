import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainModel

/-!
# The agreement chain between a family of window charts and the rational model

This is the finite form of the identity theorem of the reference proof
(`Landau.lean`, `eventuallyEq_of_eq_far_right`: two functions meromorphic on a half-plane that agree
far to the right agree near every point of it). The model is the explicit rational function
`ModelGermWeighted.weightedSum` (`= φ·s(s − 1)·Ψ(s)` in the chart), whose germs
`ModelGermChart.modelChart` are computed; the other function is given by a family of polynomials
`W(t,p,x)` in the variables `(stage, demand, datum)`: the chart of the window at the `t`-th centre,
computed for the demand `p`.

The path is `c(0,x), c(1,x), …, c(T,x)` with `c(t,x) + m(x)/2 ≐ c(t+1,x)`: the centres are half a
chart step apart, the step vector `m` is the same at every stage (the convention of
`FinitePolePilotTransfer.chartOverlap`), and every centre is at distance at least `δ = e/F` from
every pole of the model, with `|m|·(3/4) ≤ δ/2`.

Notation of `AgreementChainModel`. On the backward schedule of `Foundations/BackwardDemand`
(`k_T = P`, `k_t = D(t, k_{t+1}, x)`; `k_t = horizon D T P t x`):

* `sideInputs Q Dg Aq D T P x`: at every stage `t < T`, `chartSide Q Dg Aq D t k_{t+1} x`: the
  lengths of `Q(t,k_t,x)` and `Q(t+1,k_{t+1},x)` (degrees `Dg`), the cap
  `|Q(t,k_t,x)| ≤ Aq(t,k_t,x)` on `|ζ| ≤ 3/4`, and
  `chartOverlap Q(t+1,k_{t+1},x) Q(t,k_t,x) (k_{t+1}+2)`;
* `clockInputs Dg Aw Aq D T P x`: at every stage `t < T`,
  `stepDemand (Aw + Aq) d k_{t+1} ≤ k_t` (caps and degree at `(t, k_t, x)`);
* `pathInputs …`: at every stage `t < T`, `modelStageBody` (separations of `c(t,x)`, `c(t+1,x)`,
  the step, the cap of the polynomial part, the cap program, the two degrees).

Results:

* `model_side_of_path`: `pathInputs` and the global hypotheses give
  `sideInputs (modelProgram …) Dg Aq D T P x`: the model side of the chain needs no further input;
* `pair_inputs_of_sides`: two sides and the clocks are `WideTransformChain.pairInputs`;
* `base_of_inner`: an agreement `2^-p` on the inner disk `|ζ| ≤ 1/8` of a chart is the coefficient
  table at `p`;
* `agreement_chain`: **the finite identity theorem.** From the window side `sideInputs W Dg Aw`,
  the path, the clocks, and the agreement `2^-k_0` of `W_0` with the model chart on the inner disk
  of the first chart (`k_0 = horizon D T P 0 x`), the coefficient table of `W_T` against the
  model chart at the last centre at precision `P`:
  `|c_j(W_T) − c_j(modelChart at c(T,x))| ≤ 8^j/2^P` for `j ≤ Dg(T,P,x)`.

Not proved here, and open (all are named hypotheses):

* the window side `window : sideInputs W Dg Aw D T P x`, i.e. the lengths, the caps on
  `|ζ| ≤ 3/4` and the changes of centre of the window charts. Suppliers: for a window that is one
  polynomial table the side is proved in `AgreementChainTable` (exact re-expansion); for the
  Laplace window on the real axis the caps come from positivity
  (`WideTransformCap.wide_window_cap`) and the change of centre from
  `WideCapOverlap.stage_overlap` (which still assumes `chartRecentring` and `truncationGuard`);
  off the axis the caps are `WideTransformCharts.window_chart_cap` and the change of centre is not
  available (`WideTransformTest`, module doc);
* `path`, with the separations at every centre, and the global hypotheses `1 ≤ e, F, V`,
  `|residue| ≤ M`, `|m| ≤ U/V`, `(U/V)·(3/4) ≤ e/(2F)`;
* `clocks` (a property of the schedule `D`);
* `start` (the agreement far to the right) and the length of `W_0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChain

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalMetric (bounded subst_bounded)
open FinitePolePilotDisk (innerAgreement)
open WeightedContourNode (residue subst_residue)
open ModelGermChart (modelChart model_chart_length)
open WideTransformPair (pairRows pair_rows_of_disk)
open WideTransformChain (pairInputs pairObservation pair_chain)
open AgreementChainModel (chartSide clockBody modelStageBody modelProgram model_program_at
  model_side_stage pair_stage_of_sides)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The inputs on the backward schedule -/

/-- The side of one family at every stage `t < T`, for the demand `horizon D T P (t+1) x` of the
stage `t+1`. -/
def sideInputs (Q Dg Aq : PTm 3) (D : PR 3) (T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    chartSide Q Dg Aq D (var 0) (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
      (Syn.shift x))

/-- The clocks at every stage `t < T`. -/
def clockInputs (Dg Aw Aq : PTm 3) (D : PR 3) (T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    clockBody Dg Aw Aq D (var 0) (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
      (Syn.shift x))

/-- The hypotheses on the path at every stage `t < T`. -/
def pathInputs (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aq : PTm 3) (D : PR 3)
    (e F M L T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    modelStageBody K rb κ f r0 Ru Rt m c Dg Aq D (Syn.shift e) (Syn.shift F) (Syn.shift M)
      (Syn.shift L) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The model side of the chain from the path.** -/
theorem model_side_of_path (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aq : PTm 3) (D : PR 3)
    (T P x e F M L U V : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (path : Γ ⊢[PRAAx] pathInputs K rb κ f r0 Ru Rt m c Dg Aq D e F M L T P x) :
    Γ ⊢[PRAAx] sideInputs (modelProgram K rb κ f r0 Ru Rt m c Dg) Dg Aq D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [he, hF, hV, hres, hm, reach] using [subst_bounded, subst_residue,
    subst_inst1, PTm.subst_num]
  exact model_side_stage K rb κ f r0 Ru Rt m c Dg Aq D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift L) (Syn.shift U) (Syn.shift V) (var 0) _ (Syn.shift x) he hF hV hres hm reach
    (path.allOpen.wk.impE hlt)

/-- Two sides and the clocks are the inputs of the chain. -/
theorem pair_inputs_of_sides (W Q Dg Aw Aq : PTm 3) (D : PR 3) (T P x : PTm n)
    (window : Γ ⊢[PRAAx] sideInputs W Dg Aw D T P x) (model : Γ ⊢[PRAAx] sideInputs Q Dg Aq D T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs Dg Aw Aq D T P x) :
    Γ ⊢[PRAAx] pairInputs W Q Dg Aw Aq D T P x := by
  unfold pairInputs
  exact .allI (.impI (pair_stage_of_sides W Q Dg Aw Aq D (var 0) _ (Syn.shift x)
    (window.allOpen.wk.impE Prf.hyp0) (model.allOpen.wk.impE Prf.hyp0)
    (clocks.allOpen.wk.impE Prf.hyp0)))

/-- The inputs of the chain for a window family and the model charts along a path. -/
theorem chain_inputs (W : PTm 3) (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aw Aq : PTm 3)
    (D : PR 3) (T P x e F M L U V : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (window : Γ ⊢[PRAAx] sideInputs W Dg Aw D T P x)
    (path : Γ ⊢[PRAAx] pathInputs K rb κ f r0 Ru Rt m c Dg Aq D e F M L T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs Dg Aw Aq D T P x) :
    Γ ⊢[PRAAx] pairInputs W (modelProgram K rb κ f r0 Ru Rt m c Dg) Dg Aw Aq D T P x :=
  pair_inputs_of_sides W _ Dg Aw Aq D T P x window
    (model_side_of_path K rb κ f r0 Ru Rt m c Dg Aq D T P x e F M L U V he hF hV hres hm reach path)
    clocks

/-! ### The starting agreement and the chain -/

/-- An agreement `2^-p` with the model chart on the inner disk is the coefficient table at `p`. -/
theorem base_of_inner (W : PTm 3) (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg : PTm 3)
    (t p x : PTm n) (hW : Γ ⊢[PRAAx] length (inst3 W t p x) ≐ succ (inst3 Dg t p x))
    (start : Γ ⊢[PRAAx] innerAgreement (inst3 W t p x)
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c t x) (inst1 m x) (inst3 Dg t p x)) p) :
    Γ ⊢[PRAAx] pairObservation W (modelProgram K rb κ f r0 Ru Rt m c Dg) Dg t p x := by
  unfold pairObservation
  rw [model_program_at]
  exact pair_rows_of_disk _ _ _ _ hW (model_chart_length _ _ _ _ _ _ _ _ _ _) start

/-- **The agreement chain (finite identity theorem).** A family of window charts with its side
inputs, the model charts along a path of separated centres, the clocks, and the agreement
`2^-k_0` on the inner disk of the first chart (`k_0 = horizon D T P 0 x`) give the coefficient
table of the window chart against the model chart at the last centre, at precision `P`. -/
theorem agreement_chain (W : PTm 3) (K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Dg Aw Aq : PTm 3)
    (D : PR 3) (T P x e F M L U V : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (window : Γ ⊢[PRAAx] sideInputs W Dg Aw D T P x)
    (path : Γ ⊢[PRAAx] pathInputs K rb κ f r0 Ru Rt m c Dg Aq D e F M L T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs Dg Aw Aq D T P x)
    (hW0 : Γ ⊢[PRAAx] length (inst3 W zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (start : Γ ⊢[PRAAx] innerAgreement (inst3 W zero (horizon D T P zero x) x)
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c zero x) (inst1 m x) (inst3 Dg zero (horizon D T P zero x) x))
      (horizon D T P zero x)) :
    Γ ⊢[PRAAx] pairRows (inst3 W T P x)
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c T x) (inst1 m x) (inst3 Dg T P x)) (inst3 Dg T P x) P := by
  have obs := pair_chain W (modelProgram K rb κ f r0 Ru Rt m c Dg) Dg Aw Aq D T P x
    (chain_inputs W K rb κ f r0 Ru Rt m c Dg Aw Aq D T P x e F M L U V he hF hV hres hm reach window
      path clocks)
    (base_of_inner W K rb κ f r0 Ru Rt m c Dg zero (horizon D T P zero x) x hW0 start)
  unfold pairObservation at obs
  rw [model_program_at] at obs
  exact obs

#print axioms model_side_of_path
#print axioms agreement_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChain
