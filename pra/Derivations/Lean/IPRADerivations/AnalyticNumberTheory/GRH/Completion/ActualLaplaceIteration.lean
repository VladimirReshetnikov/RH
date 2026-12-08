import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotIteration

/-!
# Iteration of the continuation on the actual prime-remainder quadrature

`FinitePolePilotIteration.continuation_iteration` is instantiated at the weight and argument
programs `weightBody g`, `argumentBody g` of the dyadic Laplace quadrature of the prime
remainder. The stages are numbered by an object variable `t`; the datum of the quadrature at the
stage `t` is the pair `(t, x)`, which every clock of the grid `g` reads. As in the pilot, the
window, the degree, the germ and its cap at `(stage, demand, datum)` are four programs
`Nw`, `Dg`, `G`, `Bc : PTm 3`, and `D : PR 3` is the demand at the stage `t` for a demand `k` at
the stage `t+1`.

The pilot has a fifth program `Kg` for the number of nodes between the windows of consecutive
stages and the window equation `Nw(t, D(t,k,x), x) = Nw(t+1,k,x) + Kg(t,k,x)` as a hypothesis.
Here `Kg` is the truncated difference of the two windows (`excess Nw D`), and the window
equation is proved from the inequality `Nw(t+1,k,x) ≤ Nw(t, D(t,k,x), x)`.

At a stage `t < T` and a demand `k`, write `p = D(t,k,x)`, `N = Nw(t,p,x)`, `M = Nw(t+1,k,x)`,
`d = Dg(t,p,x)`, `C = G(t,p,x)`, `B = Bc(t,p,x)`, `d' = Dg(t+1,k,x)`, `C' = G(t+1,k,x)`. The
formula `actualStageBody` is the conjunction of

* density: `sourceReady g (t,x)`, `nearRows g N (t,x)`;
* germ: `length C = d+1`, `canonicalCoefficients C d (d+1)`, `|C| ≤ B` on `|z| ≤ 4`,
  `length C' = d'+1`, and the overlap `chartOverlap C' C (k+2)` of the two germs;
* quadrature: the overlap `chartOverlap F'_M F_M (k+2)` of the Taylor polynomials of the short
  window at the two stage data;
* guards: `M ≤ N`; `farNode g M (t,x) (32 · stepTail B (k+2))`; `2 · stepTail B (k+2) ≤ d+1`;
  `5(d+1) ≤ p`; `stepClock B (k+2) + 1 + (d+1) ≤ p`.

`actual_continuation_iteration`: if `actualStageBody` holds at every stage `t < T` and every
demand `k` (`actualStageInputs`), and the coefficient table of the window of stage `0` agrees
with the germ of stage `0` at the backward-computed demand `BackwardDemand.horizon D T K 0 x`,
then the coefficient table of the window of stage `T` agrees with the germ of stage `T` at the
demand `K`. Compared with the pilot: positivity is proved from the density inputs, the floor of
the far arguments from `farNode`, the window equation from `M ≤ N`, and the four clock
inequalities of the pilot (one of which, `d+1 ≤ p`, is redundant) from the last three guards.

Not proved here: `actualStageInputs` (every conjunct listed above) and the initial observation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceIteration

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualLaplaceFloor (farNode argument_floor near_prefix)
open ActualLaplaceStep (stepClock stepTail)
open FinitePolePilotChain (diskCap)
open FinitePolePilotIteration (localInputs stageBody stageInputs stageObservation continuation_iteration)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows positive_grid sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Arithmetic of the guards -/

/-- `a + s ≤ p` gives `s ≤ p` and `a ≤ p ∸ s`. -/
theorem monus_payment (a s p : PTm n) (h : Γ ⊢[PRAAx] le (a+s) p) :
    Γ ⊢[PRAAx] le s p ⋏ le a (monus p s) := by
  have hs : Γ ⊢[PRAAx] le s p := le_trans (le_congr (.eqRefl _) (add_comm _ _) (le_add_right s a)) h
  exact .andI hs (le_of_add_le_add_right (le_congr (.eqRefl _) ((eq_add_of_le hs).eqTrans (add_comm _ _)) h))

/-- `5 s ≤ p` gives `s ≤ p` and `4 s ≤ p ∸ s`. -/
theorem five_payment (s p : PTm n) (h : Γ ⊢[PRAAx] le (num 5*s) p) :
    Γ ⊢[PRAAx] le s p ⋏ le (num 4*s) (monus p s) :=
  monus_payment (num 4*s) s p (le_congr (by ipra_ring) (.eqRefl _) h)

/-! ### The window excess -/

/-- The number of nodes by which the window of the stage `t` at the demand `D(t,k,x)` exceeds
the window of the stage `t+1` at the demand `k`, in the variables `(t, k, x)`. -/
def excess (Nw : PTm 3) (D : PR 3) : PTm 3 :=
  monus (inst3 Nw (var 0) (ap3 D (var 0) (var 1) (var 2)) (var 2)) (inst3 Nw (succ (var 0)) (var 1) (var 2))

theorem excess_at (Nw : PTm 3) (D : PR 3) (t k x : PTm n) :
    inst3 (excess Nw D) t k x = monus (inst3 Nw t (ap3 D t k x) x) (inst3 Nw (succ t) k x) := by
  show Syn.subst ![t,k,x] (excess Nw D) = _
  simp [excess]

/-! ### The inputs of one stage -/

/-- The inputs at the stage `t` for the demand `k` at the stage `t+1`, on the actual
quadrature. -/
def actualStageBody (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  let N := inst3 Nw t p x
  let M := inst3 Nw (succ t) k x
  let d := inst3 Dg t p x
  let C := inst3 G t p x
  let B := inst3 Bc t p x
  let d' := inst3 Dg (succ t) k x
  let C' := inst3 G (succ t) k x
  let y := pairT t x
  let y' := pairT (succ t) x
  sourceReady g y ⋏ nearRows g N y ⋏
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 4) one B one ⋏
  (length C' ≐ succ d') ⋏ chartOverlap C' C (k+two) ⋏
  chartOverlap (buffer (weightBody g) (argumentBody g) d' M y') (buffer (weightBody g) (argumentBody g) d M y)
    (k+two) ⋏
  le M N ⋏ farNode g M y (num 32*stepTail B (k+two)) ⋏ le (two*stepTail B (k+two)) (succ d) ⋏
  le (num 5*succ d) p ⋏ le (succ (stepClock B (k+two))+succ d) p

/-- The stage inputs at every stage `t < T` and every demand `k`. -/
def actualStageInputs (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T x : PTm n) : Fm PTm n :=
  .all (.all (lt (var 1) (Syn.shift (Syn.shift T)) ⟶
    actualStageBody g Nw Dg G Bc D (var 1) (var 0) (Syn.shift (Syn.shift x))))

/-- The inputs of one stage on the actual quadrature give the inputs of the pilot. -/
theorem stage_body (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] actualStageBody g Nw Dg G Bc D t k x) :
    Γ ⊢[PRAAx] stageBody (weightBody g) (argumentBody g) Nw Dg G Bc (excess Nw D) D t k x := by
  let p := ap3 D t k x
  let N := inst3 Nw t p x
  let M := inst3 Nw (succ t) k x
  let K := monus N M
  let d := inst3 Dg t p x
  let C := inst3 G t p x
  let B := inst3 Bc t p x
  let d' := inst3 Dg (succ t) k x
  let C' := inst3 G (succ t) k x
  let y := pairT t x
  let y' := pairT (succ t) x
  have r1 := h.andE₂
  have r2 := r1.andE₂
  have r3 := r2.andE₂
  have r4 := r3.andE₂
  have r5 := r4.andE₂
  have r6 := r5.andE₂
  have r7 := r6.andE₂
  have r8 := r7.andE₂
  have r9 := r8.andE₂
  have r10 := r9.andE₂
  have r11 := r10.andE₂
  have hs : Γ ⊢[PRAAx] sourceReady g y := h.andE₁
  have hMN : Γ ⊢[PRAAx] le M N := r8.andE₁
  have window : Γ ⊢[PRAAx] N ≐ M+K := eq_add_of_le hMN
  have covered : Γ ⊢[PRAAx] le (M+K) N := le_of_eq_add (d := zero) (window.eqTrans (add_zero _).eqSymm)
  have near : Γ ⊢[PRAAx] nearRows g (M+K) y := near_prefix g (M+K) N y covered r1.andE₁
  have positive := positive_grid g (M+K) y hs near
  have floor := argument_floor g M K y (num 32*stepTail B (k+two)) hs r9.andE₁
  have five := five_payment (succ d) p r11.andE₁
  have clock := monus_payment (succ (stepClock B (k+two))) (succ d) p r11.andE₂
  have inputs : Γ ⊢[PRAAx] localInputs (weightBody g) (argumentBody g) M K d y C B p d' y' C' k :=
    .andI positive.andE₁ (.andI positive.andE₂ (.andI r2.andE₁ (.andI r3.andE₁ (.andI r4.andE₁ (.andI r5.andE₁
      (.andI r7.andE₁ (.andI r6.andE₁ (.andI five.andE₁ (.andI floor (.andI r10.andE₁
        (.andI five.andE₂ clock.andE₂)))))))))))
  have body : Γ ⊢[PRAAx] (N ≐ M+K) ⋏ localInputs (weightBody g) (argumentBody g) M K d y C B p d' y' C' k :=
    .andI window inputs
  unfold stageBody
  rw [excess_at]
  exact body

theorem stage_inputs (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T x : PTm n)
    (h : Γ ⊢[PRAAx] actualStageInputs g Nw Dg G Bc D T x) :
    Γ ⊢[PRAAx] stageInputs (weightBody g) (argumentBody g) Nw Dg G Bc (excess Nw D) D T x := by
  refine .allI (.allI (.impI ?_))
  exact stage_body g Nw Dg G Bc D (var 1) (var 0) _ ((h.allOpen.allOpen).wk.impE Prf.hyp0)

/-! ### The iteration -/

/-- The iteration on the actual quadrature. From the stage inputs at all stages below `T` and
the observation at the stage zero at the backward-computed demand, the observation at the stage
`T` at the demand `K`. -/
theorem actual_continuation_iteration (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] actualStageInputs g Nw Dg G Bc D T x)
    (base : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G zero
      (BackwardDemand.horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G T K x :=
  continuation_iteration (weightBody g) (argumentBody g) Nw Dg G Bc (excess Nw D) D T K x
    (stage_inputs g Nw Dg G Bc D T x inputs) base

#print axioms actual_continuation_iteration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceIteration
