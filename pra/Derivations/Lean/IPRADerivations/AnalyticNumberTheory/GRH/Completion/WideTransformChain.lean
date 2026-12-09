import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleOnSchedule

/-!
# A chain of charts of two polynomial families, iterated by backward demands

Two families of polynomials are given by programs in the variables `(stage, demand, datum)`: the
charts `W(t,p,x)` of one function (in the application, the rotated window at the `t`-th centre of a
vertical path) and the charts `Q(t,p,x)` of another (a germ of the continued transform at the same
centre), of degree `Dg(t,p,x)`, with caps `Aw(t,p,x)`, `Aq(t,p,x)` on `|z| ≤ 3/4`. Chart
conventions are those of `WideTransformPair`: the centre of the chart `t+1` is the point `z = 1/2`
of the chart `t`.

The observation at `(t, p, x)` is the coefficient table `WideTransformPair.pairRows` of the two
charts at precision `p` (`pairObservation`); its packed code for `Foundations/BackwardDemand` is
`pairCode` (`pair_correct`). The number of charts is an object term `T`.

* `pairStageBody`: the inputs of one step at the stage `t` for the demand `k` of the stage `t+1`
  (`p = D(t,k,x)`): lengths of the four charts, the two caps at `t`, the overlaps of the charts
  `t+1` with the charts `t` at `k+2`, and the clock `stepDemand (Aw+Aq) d k ≤ p`.
* `pair_chain`: the inputs at every stage `t < T` on the backward schedule (`pairInputs`) and the
  table at the stage `0` at the backward-computed demand `horizon D T K 0 x` give the table at the
  stage `T` at the demand `K`.
* `chain_exit`: with the caps at the stage `T` and `stepDemand (Aw+Aq) d k ≤ K`, for every `e`,
  `v` of norm at most one, `|W_T(e·(4+v)/8) - Q_T(e·(4+v)/8)| ≤ 2^-(k+2)`.

Error growth: the step demands `p = 2^9(k + L + 6) - L - 5 + ℓ` with `L = binaryLength (Aw+Aq)`,
`ℓ = binaryLength (d+1)` (`WideTransformPair.stepDemand`), so a chain of `T` steps started at the
output `k` demands `≈ 2^(9T) (k + L + 6 + ℓ/511)` at its first chart: exponential in the number of
charts and logarithmic in the degree.

Not proved here: nothing beyond the displayed hypotheses (`inputs`, `base` and the exit data).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformChain

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon observation)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open FinitePolePilotChain (diskCap)
open FinitePolePilotIteration (distanceAtom embedding)
open FinitePolePilotTransfer (chartOverlap)
open ActualScheduleOnSchedule (scheduleStep transfer_on_schedule)
open WideTransformPair (pairRows subst_pairRows stepDemand pair_step rotated_pair_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The observation and its packed code -/

/-- The table of the two charts at the stage `t`, demand `p`, datum `x`. -/
def pairObservation (W Q Dg : PTm 3) (t p x : PTm n) : Fm PTm n :=
  pairRows (inst3 W t p x) (inst3 Q t p x) (inst3 Dg t p x) p

/-- The observation in the bounded syntax, in the variables `(stage, demand, datum)`. -/
def pairSyntax (W Q Dg : PTm 3) : BFm 3 :=
  .all (succ Dg) (distanceAtom (coefficient (Syn.shift W) (Syn.shift Dg) (var 0))
    (coefficient (Syn.shift Q) (Syn.shift Dg) (var 0)) (unit (num 3*var 0)) (unit (Syn.shift (var 1 : PTm 3))))

theorem pair_formula (W Q Dg : PTm 3) : formula (pairSyntax W Q Dg) = pairRows W Q Dg (var 1) := rfl

theorem pair_at (W Q Dg : PTm 3) (t p x : PTm n) :
    (formula (pairSyntax W Q Dg)).subst ![t,p,x] = pairObservation W Q Dg t p x := by
  rw [pair_formula,subst_pairRows]
  simp [pairObservation,inst3]

/-- The packed code of the observation. -/
def pairCode (W Q Dg : PTm 3) : BoundedFormulas.BF := BoundedSyntax.compile (pairSyntax W Q Dg) embedding

private theorem embedding_at (t p x : PTm n) (i : Fin 3) :
    Γ ⊢[PRAAx] BoundedFormulas.at1 (embedding i) (pairT t (pairT p x)) ≐ (![t,p,x] : Fin 3 → PTm n) i := by
  fin_cases i
  · simpa [embedding,BoundedFormulas.at1] using fst_pair (Γ := Γ) t (pairT p x)
  · simpa [embedding,BoundedFormulas.at1] using
      (congrFst (snd_pair (Γ := Γ) t (pairT p x))).eqTrans (fst_pair p x)
  · simpa [embedding,BoundedFormulas.at1] using
      (congrSnd (snd_pair (Γ := Γ) t (pairT p x))).eqTrans (snd_pair p x)

theorem pair_correct (W Q Dg : PTm 3) (t p x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (observation (pairCode W Q Dg) t p x) (pairObservation W Q Dg t p x) := by
  have checked := BoundedSyntax.compile_correct (Γ := Γ) (pairSyntax W Q Dg) embedding
    (pairT t (pairT p x)) ![t,p,x] (embedding_at t p x)
  simpa only [pairCode,BackwardDemand.observation,pair_at] using checked

/-! ### One stage and the iteration -/

/-- The inputs at the stage `t` for the demand `k` of the stage `t+1`, with `p = D(t,k,x)`. -/
def pairStageBody (W Q Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  (length (inst3 W t p x) ≐ succ (inst3 Dg t p x)) ⋏ (length (inst3 Q t p x) ≐ succ (inst3 Dg t p x)) ⋏
  (length (inst3 W (succ t) k x) ≐ succ (inst3 Dg (succ t) k x)) ⋏
  (length (inst3 Q (succ t) k x) ≐ succ (inst3 Dg (succ t) k x)) ⋏
  diskCap (inst3 W t p x) (num 3) (num 4) (inst3 Aw t p x) one ⋏
  diskCap (inst3 Q t p x) (num 3) (num 4) (inst3 Aq t p x) one ⋏
  chartOverlap (inst3 W (succ t) k x) (inst3 W t p x) (k+two) ⋏
  chartOverlap (inst3 Q (succ t) k x) (inst3 Q t p x) (k+two) ⋏
  le (stepDemand (inst3 Aw t p x+inst3 Aq t p x) (inst3 Dg t p x) k) p

/-- One stage: the table at `(t, D(t,k,x))` gives the table at `(t+1, k)`. -/
theorem pair_stage_step (W Q Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] pairStageBody W Q Dg Aw Aq D t k x)
    (obs : Γ ⊢[PRAAx] pairObservation W Q Dg t (ap3 D t k x) x) :
    Γ ⊢[PRAAx] pairObservation W Q Dg (succ t) k x := by
  have r1 := h.andE₂
  have r2 := r1.andE₂
  have r3 := r2.andE₂
  have r4 := r3.andE₂
  have r5 := r4.andE₂
  have r6 := r5.andE₂
  have r7 := r6.andE₂
  have r8 := r7.andE₂
  exact pair_step _ _ _ _ _ _ _ _ _ k h.andE₁ r1.andE₁ r2.andE₁ r3.andE₁ r4.andE₁ r5.andE₁ r6.andE₁ r7.andE₁ r8 obs

/-- The stage inputs on the backward schedule: at every stage `t < T`, the inputs for the demand
`horizon D T K (t+1) x` of the stage `t+1`. -/
def pairInputs (W Q Dg Aw Aq : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    pairStageBody W Q Dg Aw Aq D (var 0) (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x))
      (Syn.shift x))

/-- **The chain.** From the stage inputs on the backward schedule and the table at the stage `0`
at the backward-computed demand, the table at the stage `T` at the demand `K`. -/
theorem pair_chain (W Q Dg Aw Aq : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] pairInputs W Q Dg Aw Aq D T K x)
    (base : Γ ⊢[PRAAx] pairObservation W Q Dg zero (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] pairObservation W Q Dg T K x := by
  let A := pairCode W Q Dg
  have step : Γ ⊢[PRAAx] scheduleStep A D T K x := by
    refine .allI (.impI (.impI ?_))
    let X : PTm (n+1) := Syn.shift x
    let k : PTm (n+1) := horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) X
    let p : PTm (n+1) := ap3 D (var 0) k X
    let Δ : List (Fm PTm (n+1)) := observation A (var 0) p X :: lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
    have held : Δ ⊢[PRAAx] observation A (var 0) p X := Prf.hyp0
    have obs := (pair_correct W Q Dg (var 0) p X).iffMp held
    have body : Δ ⊢[PRAAx] pairStageBody W Q Dg Aw Aq D (var 0) k X := inputs.allOpen.wk.wk.impE Prf.hyp1
    exact (pair_correct W Q Dg (succ (var 0)) k X).iffMpr (pair_stage_step W Q Dg Aw Aq D (var 0) k X body obs)
  exact (pair_correct W Q Dg T K x).iffMp
    (transfer_on_schedule A D T K x ((pair_correct W Q Dg _ _ _).iffMpr base) step)

/-- **Exit from the last chart.** The chain, the caps at the stage `T` and
`stepDemand (Aw+Aq) d k ≤ K` give `|W_T(e·(4+v)/8) - Q_T(e·(4+v)/8)| ≤ 2^-(k+2)` for every `e`, `v`
of norm at most one. -/
theorem chain_exit (W Q Dg Aw Aq : PTm 3) (D : PR 3) (T K x k e v : PTm n)
    (inputs : Γ ⊢[PRAAx] pairInputs W Q Dg Aw Aq D T K x)
    (base : Γ ⊢[PRAAx] pairObservation W Q Dg zero (horizon D T K zero x) x)
    (hW : Γ ⊢[PRAAx] length (inst3 W T K x) ≐ succ (inst3 Dg T K x))
    (hQ : Γ ⊢[PRAAx] length (inst3 Q T K x) ≐ succ (inst3 Dg T K x))
    (capW : Γ ⊢[PRAAx] diskCap (inst3 W T K x) (num 3) (num 4) (inst3 Aw T K x) one)
    (capQ : Γ ⊢[PRAAx] diskCap (inst3 Q T K x) (num 3) (num 4) (inst3 Aq T K x) one)
    (final : Γ ⊢[PRAAx] le (stepDemand (inst3 Aw T K x+inst3 Aq T K x) (inst3 Dg T K x) k) K)
    (he : Γ ⊢[PRAAx] bounded e one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (inst3 W T K x) (qmul e (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      (evaluate (inst3 Q T K x) (qmul e (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      one (unit (k+two)) :=
  rotated_pair_point _ _ _ _ _ K k e v hW hQ capW capQ final (pair_chain W Q Dg Aw Aq D T K x inputs base) he hv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideTransformChain
