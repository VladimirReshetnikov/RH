import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTransfer
import IPRADerivations.Foundations.BackwardDemand
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Iteration of the finite continuation by backward demands

The stages of the continuation are numbered by an object variable `t`; the datum of the
quadrature at stage `t` is the pair `(t, x)`. The window, the degree, the germ polynomial and
its cap at a stage depend on the stage and on the precision demanded there; they are given by
five fixed programs in the variables `(stage, demand, datum)`:

* `Nw`, `Dg`, `G`, `Bc`: window, degree, germ and germ cap at `(t, p, x)`;
* `Kg`: the number of nodes by which the window of stage `t` exceeds the window of stage `t+1`,
  at `(t, k, x)` where `k` is the demand at stage `t+1`.

The demand at stage `t` for a demand `k` at stage `t+1` is `D(t, k, x)` for a fixed `D : PR 3`.
The observation at `(t, p, x)` is the bounded table `FinitePolePilotTransfer.coefficientRows` of
the window `Nw(t,p,x)` against the germ `G(t,p,x)` at degree `Dg(t,p,x)` and precision `p`
(`stageObservation`); its packed code for `Foundations/BackwardDemand` is `obsCode`
(`obs_correct`).

`continuation_iteration`: if the stage inputs hold at every stage `t < T` and every demand `k`
(`stageInputs`), and the observation holds at stage `0` at the backward-computed demand
`BackwardDemand.horizon D T K 0 x`, then it holds at stage `T` at the demand `K`. The number of
stages `T` is an object term. `stageInputs` is the conjunction, written out in `stageBody` and
`FinitePolePilotTransfer.localInputs`, of: the window equation
`Nw(t, D(t,k,x), x) = Nw(t+1,k,x) + Kg(t,k,x)`; positivity of the quadrature at stage `t`;
length, canonical coefficients and cap of the germ; the two overlaps with stage `t+1`; the floor
of the far arguments; and the four clock inequalities of `local_transfer`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotIteration

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFubini (column)
open GaussianRationalMetric (distanceBounded qnormSq qsub squaredTolerance)
open GaussianRootSchedule (binaryLength)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (argumentFloor)
open FinitePolePilotTransfer (coefficientRows subst_coefficientRows chartOverlap local_transfer)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderTwoRadiusChain (clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The inputs of one stage -/

/-- The inputs of `FinitePolePilotTransfer.local_transfer` other than the observation, as one
formula. -/
def localInputs (weight argument : PTm 2) (M K d y C B p d' y' C' k : PTm n) : Fm PTm n :=
  let Mo := num 3*(B+one)
  let q := inputPrecision Mo (clock Mo (k+two) (num 8))
  let t := q+binaryLength (two*(two*(B+one)))+one
  positiveTerms weight (M+K) y ⋏ positiveTerms argument (M+K) y ⋏
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 4) one B one ⋏
  (length C' ≐ succ d') ⋏
  chartOverlap (buffer weight argument d' M y') (buffer weight argument d M y) (k+two) ⋏
  chartOverlap C' C (k+two) ⋏
  le (succ d) p ⋏ argumentFloor argument M K y (num 32*t) ⋏ le (two*t) (succ d) ⋏
  le (num 4*succ d) (monus p (succ d)) ⋏ le (succ q) (monus p (succ d))

theorem local_of_inputs (weight argument : PTm 2) (M K d y C B p d' y' C' k : PTm n)
    (h : Γ ⊢[PRAAx] localInputs weight argument M K d y C B p d' y' C' k)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument (M+K) d y C p) :
    Γ ⊢[PRAAx] coefficientRows weight argument M d' y' C' k := by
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
  exact local_transfer weight argument M K d y C B p d' y' C' k h.andE₁ r1.andE₁ r2.andE₁ r3.andE₁ r4.andE₁
    r5.andE₁ r6.andE₁ r7.andE₁ r8.andE₁ obs r9.andE₁ r10.andE₁ r11.andE₁ r11.andE₂

theorem rows_window_congr (weight argument : PTm 2) {N N' : PTm n} (d y C p : PTm n)
    (hN : Γ ⊢[PRAAx] N ≐ N') (h : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p) :
    Γ ⊢[PRAAx] coefficientRows weight argument N' d y C p := by
  have e := Prf.eqSubst (coefficientRows weight argument (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    ![N,d,y,C,p] ![N',d,y,C,p]
    (fun i => by fin_cases i; exact hN; all_goals exact .eqRefl _) (by simpa using h)
  simpa using e

/-! ### The observation and its packed code -/

/-- The observation at stage `t`, demand `p` and datum `x`. -/
def stageObservation (weight argument : PTm 2) (Nw Dg G : PTm 3) (t p x : PTm n) : Fm PTm n :=
  coefficientRows weight argument (inst3 Nw t p x) (inst3 Dg t p x) (pairT t x) (inst3 G t p x) p

/-- The atom `|q - r| ≤ A/B` in the bounded syntax. -/
def distanceAtom {m : ℕ} (q r A B : PTm m) : BFm m :=
  .le (RationalArgmin.left (qnormSq (qsub q r)) (squaredTolerance A B))
    (RationalArgmin.left (squaredTolerance A B) (qnormSq (qsub q r)))

theorem distance_atom {m : ℕ} (q r A B : PTm m) : formula (distanceAtom q r A B) = distanceBounded q r A B := rfl

/-- The observation in the bounded syntax, in the variables `(stage, demand, datum)`. -/
def obsSyntax (weight argument : PTm 2) (Nw Dg G : PTm 3) : BFm 3 :=
  .all (succ Dg) (distanceAtom
    (column (matrix weight argument) (var 0) (Syn.shift Nw) (Syn.shift (pairT (var 0) (var 2))))
    (coefficient (Syn.shift G) (Syn.shift Dg) (var 0)) (unit (num 3*var 0)) (unit (Syn.shift (var 1 : PTm 3))))

theorem obs_formula (weight argument : PTm 2) (Nw Dg G : PTm 3) :
    formula (obsSyntax weight argument Nw Dg G) =
      coefficientRows weight argument Nw Dg (pairT (var 0) (var 2)) G (var 1) := rfl

theorem obs_at (weight argument : PTm 2) (Nw Dg G : PTm 3) (t p x : PTm n) :
    (formula (obsSyntax weight argument Nw Dg G)).subst ![t,p,x] =
      stageObservation weight argument Nw Dg G t p x := by
  rw [obs_formula,subst_coefficientRows]
  simp [stageObservation,inst3]

def embedding : Fin 3 → PTm 1 := ![fstT (var 0), fstT (sndT (var 0)), sndT (sndT (var 0))]

/-- The packed code of the observation for the backward-demand transfer. -/
def obsCode (weight argument : PTm 2) (Nw Dg G : PTm 3) : BoundedFormulas.BF :=
  BoundedSyntax.compile (obsSyntax weight argument Nw Dg G) embedding

private theorem embedding_at (t p x : PTm n) (i : Fin 3) :
    Γ ⊢[PRAAx] BoundedFormulas.at1 (embedding i) (pairT t (pairT p x)) ≐ (![t,p,x] : Fin 3 → PTm n) i := by
  fin_cases i
  · simpa [embedding,BoundedFormulas.at1] using fst_pair (Γ := Γ) t (pairT p x)
  · simpa [embedding,BoundedFormulas.at1] using
      (congrFst (snd_pair (Γ := Γ) t (pairT p x))).eqTrans (fst_pair p x)
  · simpa [embedding,BoundedFormulas.at1] using
      (congrSnd (snd_pair (Γ := Γ) t (pairT p x))).eqTrans (snd_pair p x)

theorem obs_correct (weight argument : PTm 2) (Nw Dg G : PTm 3) (t p x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (BackwardDemand.observation (obsCode weight argument Nw Dg G) t p x)
      (stageObservation weight argument Nw Dg G t p x) := by
  have checked := BoundedSyntax.compile_correct (Γ := Γ) (obsSyntax weight argument Nw Dg G) embedding
    (pairT t (pairT p x)) ![t,p,x] (embedding_at t p x)
  simpa only [obsCode,BackwardDemand.observation,obs_at] using checked

/-! ### The stage inputs and the iteration -/

/-- The inputs at stage `t` for the demand `k` at stage `t+1`, with `p = D(t,k,x)`. -/
def stageBody (weight argument : PTm 2) (Nw Dg G Bc Kg : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  (inst3 Nw t (ap3 D t k x) x ≐ inst3 Nw (succ t) k x+inst3 Kg t k x) ⋏
  localInputs weight argument (inst3 Nw (succ t) k x) (inst3 Kg t k x) (inst3 Dg t (ap3 D t k x) x) (pairT t x)
    (inst3 G t (ap3 D t k x) x) (inst3 Bc t (ap3 D t k x) x) (ap3 D t k x)
    (inst3 Dg (succ t) k x) (pairT (succ t) x) (inst3 G (succ t) k x) k

/-- The stage inputs at every stage `t < T` and every demand `k`. -/
def stageInputs (weight argument : PTm 2) (Nw Dg G Bc Kg : PTm 3) (D : PR 3) (T x : PTm n) : Fm PTm n :=
  .all (.all (lt (var 1) (Syn.shift (Syn.shift T)) ⟶
    stageBody weight argument Nw Dg G Bc Kg D (var 1) (var 0) (Syn.shift (Syn.shift x))))

/-- One stage: the observation at `(t, D(t,k,x))` gives the observation at `(t+1, k)`. -/
theorem stage_step (weight argument : PTm 2) (Nw Dg G Bc Kg : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] stageBody weight argument Nw Dg G Bc Kg D t k x)
    (obs : Γ ⊢[PRAAx] stageObservation weight argument Nw Dg G t (ap3 D t k x) x) :
    Γ ⊢[PRAAx] stageObservation weight argument Nw Dg G (succ t) k x :=
  local_of_inputs weight argument _ _ _ _ _ _ _ _ _ _ _ h.andE₂
    (rows_window_congr weight argument _ _ _ _ h.andE₁ obs)

/-- The iteration. From the stage inputs at all stages below `T` and the observation at stage
zero at the backward-computed demand, the observation at stage `T` at the demand `K`. -/
theorem continuation_iteration (weight argument : PTm 2) (Nw Dg G Bc Kg : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] stageInputs weight argument Nw Dg G Bc Kg D T x)
    (base : Γ ⊢[PRAAx] stageObservation weight argument Nw Dg G zero (BackwardDemand.horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation weight argument Nw Dg G T K x := by
  let A := obsCode weight argument Nw Dg G
  have step : Γ ⊢[PRAAx] BackwardDemand.localStep A D T x := by
    refine .allI (.allI (.impI (.impI ?_)))
    let X : PTm (n+1+1) := Syn.shift (Syn.shift x)
    let p : PTm (n+1+1) := ap3 D (var 1) (var 0) X
    let Δ : List (Fm PTm (n+1+1)) := BackwardDemand.observation A (var 1) p X ::
      lt (var 1) (Syn.shift (Syn.shift T)) :: (Γ.map Fm.shift).map Fm.shift
    have inp : Δ ⊢[PRAAx] stageBody weight argument Nw Dg G Bc Kg D (var 1) (var 0) X :=
      (inputs.allOpen.allOpen).wk.wk.impE Prf.hyp1
    have held : Δ ⊢[PRAAx] BackwardDemand.observation A (var 1) p X := Prf.hyp0
    have obs := (obs_correct weight argument Nw Dg G (var 1) p X).iffMp held
    exact (obs_correct weight argument Nw Dg G (succ (var 1)) (var 0) X).iffMpr
      (stage_step weight argument Nw Dg G Bc Kg D (var 1) (var 0) X inp obs)
  exact (obs_correct weight argument Nw Dg G T K x).iffMp
    (BackwardDemand.transfer A D T K x ((obs_correct weight argument Nw Dg G _ _ _).iffMpr base) step)

#print axioms continuation_iteration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotIteration
