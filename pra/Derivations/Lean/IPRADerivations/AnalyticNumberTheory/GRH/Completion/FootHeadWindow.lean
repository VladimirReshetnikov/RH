import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinRestage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalTurnArguments

/-!
# The head of a window of the schedule: its node count, the floor of the tail, the bound of its arguments

## Notation

`G` is a kernel grid (`PrimeRemainderDyadicLaplaceQuadrature.Grid`) with the shift `u/v`, the dyadic
denominator `b` and the offset `o`; `u₀`, `v₀`, `b₀` are their values at the datum `(0, x)`. The
arguments of its nodes are `argumentBody G`; `restage T a` (`FootJoinRestage`) reads a program at the
stage datum `(T(x), x)`. For an argument floor `A`, `ActualScheduleWindow.windowAt G A x =
2^(doublings G A x)·b₀` with `doublings G A x = 2 + ⌊2·A·v₀/u₀⌋`.

* `headCount G tt`: the program `x ↦ windowAt G (32·tt(x)) x` of the datum: the node count of the
  HEAD for the tail exponent `t = tt(x)`. It reads the grid at the stage zero and the program `tt`
  only; it does not read the stage or the demand of the window it is the head of.

## Results (arbitrary grid, programs and terms, arbitrary context)

* `head_window_le`, `head_count_le`: `windowAt G A x ≤ windowProgram G cap (s, k, x)` if `A ≤ k`;
  the head is inside the window of the stage `T(x)` at the demand `P(x)` if `32·tt(x) ≤ P(x)`;
* `restage_floor`, `head_floor`: **the floor of the tail.** Under `sourceReady G (T(x), x)` and
  `gridGuards G A (T(x)) x`, every node `M + i` with `M ≥ windowAt G A x` has restaged argument at
  least `A`: `argumentFloor (restage T (argumentBody G)) M K x A` for every `K`
  (`ActualScheduleWindow.far_node_window`, `ActualLaplaceFloor.argument_floor`);
* `head_half_bounded`: **the arguments of the head.** `|a_i/2| ≤ Rh` at the stage datum `(t, x)`
  for every `i < windowAt G A x`, under `sourceReady G (t,x)`, `stageFree G t x`, the offset guard
  `o(t,x) ≤ b₀` and `u₀·(doublings G A x + 1) ≤ 2·Rh·v₀` (`NodeArgumentsHarmonic.half_bounded_of_window`);
* `head_pay`: the last inequality for `Rh = A + 2·⌈u₀/v₀⌉` (`SlackScheduleProgram.shiftCeil`), from
  `1 ≤ u₀`, `1 ≤ v₀`. So `|a_i| ≤ 2·A + 4·⌈u₀/v₀⌉`, and for `A = 32·t`: `|a_i| ≤ 64·t + 4·⌈u₀/v₀⌉`;
* `turned_fraction_bounded`: `|v·b_i| ≤ R` from `|v| ≤ Un/Ud`, `|b_i/2| ≤ Rh` and
  `Un·(2·Rh) ≤ R·Ud`;
* `head_arguments_bounded`: **`summandsBounded (turnedArgument u (restage T (argumentBody G)))
  (windowAt G A x) x R one`** from the above with `|u(x)| ≤ Un/Ud` and
  `Un·(2·(A + 2·⌈u₀/v₀⌉)) ≤ R·Ud`.

Not proved here (named hypotheses): `sourceReady` and `gridGuards` of the grid at the stage datum
`(T(x), x)` (the third conjunct of `gridGuards` asks the factorial horizon of the grid at that datum
to exceed the mesh point of the node `windowAt G A x`: a lower bound on the horizon in terms of the
floor `A`); the offset guard; `1 ≤ v₀`; the bound `Un/Ud` of the direction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded subst_radiusPoint)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open RationalArgmin (rationalLE)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady argumentBody)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open KernelNodesTerm (halfPoint subst_halfPoint)
open ActualLaplaceFloor (argument_floor)
open ActualScheduleWindow (doublings windowAt subst_windowAt windowProgram window_at window_mono
  floorAt stageFree gridGuards far_node_window succ_pred)
open SlackScheduleProgram (shiftCeil)
open NodeArgumentsHarmonic (halfBounded subst_halfBounded half_bounded_of_window)
open FinitePolePilotTail (argumentFloor subst_argumentFloor)
open FootJoinRestage (restage restage_at atLast at_last)
open VerticalTurnArguments (turnedArgument turnedTerms subst_turnedTerms turned_term_at
  turned_argument_terms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The node count of the head -/

/-- The node count of the head for the tail exponent `tt(x)`: `windowAt G (32·tt(x)) x`. -/
def headCount (G : Grid) (tt : PTm 1) : PTm 1 := windowAt G (num 32*scalarAt tt (var 0)) (var 0)

theorem head_count_at (G : Grid) (tt : PTm 1) (x : PTm n) :
    inst1 (headCount G tt) x = windowAt G (num 32*scalarAt tt x) x := by
  simp [inst1, headCount, subst_scalarAt]

/-- The window of an argument floor `A ≤ k` is inside the window of the schedule at the demand
`k`, at every stage. -/
theorem head_window_le (G : Grid) (cap : PTm 2) (A s k x : PTm n) (h : Γ ⊢[PRAAx] le A k) :
    Γ ⊢[PRAAx] le (windowAt G A x) (inst3 (windowProgram G cap) s k x) := by
  rw [window_at]
  refine window_mono G _ _ x (le_trans h ?_)
  unfold floorAt
  exact le_add_left _ _

/-- **The head is inside the window of the stage `T(x)` at the demand `P(x)`** if
`32·tt(x) ≤ P(x)`. -/
theorem head_count_le (G : Grid) (cap : PTm 2) (T P tt : PTm 1) (x : PTm n)
    (h : Γ ⊢[PRAAx] le (num 32*scalarAt tt x) (scalarAt P x)) :
    Γ ⊢[PRAAx] le (inst1 (headCount G tt) x) (inst1 (atLast T P (windowProgram G cap)) x) := by
  rw [head_count_at, at_last]
  exact head_window_le G cap _ _ _ x h

/-! ### The floor of the tail -/

theorem floor_at (a : PTm 2) (M K x A i : PTm n) (h : Γ ⊢[PRAAx] argumentFloor a M K x A)
    (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A one)) (fstT (inst2 a (M+i) x)) := by
  ipra_elim h at i with [hi] using [argumentFloor]

/-- A floor of the arguments at the stage datum `(T(x), x)` is a floor of the restaged arguments
at `x`. -/
theorem restage_floor (T : PTm 1) (a : PTm 2) (M K x A : PTm n)
    (h : Γ ⊢[PRAAx] argumentFloor a M K (pairT (scalarAt T x) x) A) :
    Γ ⊢[PRAAx] argumentFloor (restage T a) M K x A := by
  unfold argumentFloor
  ipra_enter [hi] with [h] using [subst_argumentFloor, subst_pairT, subst_scalarAt,
    subst_radiusPoint]
  rw [restage_at]
  exact floor_at a _ _ _ _ (var 0) h hi

/-- **The floor of the tail**: every node from `M ≥ windowAt G A x` on has restaged argument at
least `A`. -/
theorem head_floor (G : Grid) (T : PTm 1) (A M K x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady G (pairT (scalarAt T x) x))
    (guards : Γ ⊢[PRAAx] gridGuards G A (scalarAt T x) x)
    (cover : Γ ⊢[PRAAx] le (windowAt G A x) M) :
    Γ ⊢[PRAAx] argumentFloor (restage T (argumentBody G)) M K x A :=
  restage_floor T (argumentBody G) M K x A
    (argument_floor G M K (pairT (scalarAt T x) x) A hs
      (far_node_window G A M (scalarAt T x) x hs guards cover))

/-! ### The arguments of the head -/

/-- **`|a_i/2| ≤ Rh` at every node of the head**, at the stage datum `(t, x)`. -/
theorem head_half_bounded (G : Grid) (A t x Rh : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady G (pairT t x))
    (free : Γ ⊢[PRAAx] stageFree G t x)
    (offset : Γ ⊢[PRAAx] le (scalarAt G.offset (pairT t x)) (nodeDen G (pairT zero x)))
    (pay : Γ ⊢[PRAAx] le (scalarAt G.shiftNumerator (pairT zero x)*succ (doublings G A x))
      (two*Rh*scalarAt G.shiftDenominator (pairT zero x))) :
    Γ ⊢[PRAAx] halfBounded (argumentBody G) (windowAt G A x) (pairT t x) Rh := by
  have hden : Γ ⊢[PRAAx] nodeDen G (pairT t x) ≐ nodeDen G (pairT zero x) :=
    congrAp2 powF free.andE₁ (.eqRefl two)
  have hD : Γ ⊢[PRAAx] le two (pw two (doublings G A x)) := by unfold doublings; ipra_pow_le
  have pay' : Γ ⊢[PRAAx] le (scalarAt G.shiftNumerator (pairT t x)*succ (doublings G A x))
      (two*Rh*scalarAt G.shiftDenominator (pairT t x)) :=
    le_congr (congrMul free.andE₂.andE₁.eqSymm (.eqRefl _))
      (congrMul (.eqRefl _) free.andE₂.andE₂.eqSymm) pay
  exact half_bounded_of_window G (pairT t x) _ (doublings G A x) (nodeDen G (pairT zero x)) Rh hs
    (.andI (.eqRefl _) (.andI hden (.andI offset (.andI hD pay'))))

/-- The payment of `head_half_bounded` for `Rh = A + 2·⌈u₀/v₀⌉`. -/
theorem head_pay (G : Grid) (A x : PTm n)
    (pos : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator (pairT zero x)))
    (hv1 : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator (pairT zero x))) :
    Γ ⊢[PRAAx] le (scalarAt G.shiftNumerator (pairT zero x)*succ (doublings G A x))
      (two*(A+two*shiftCeil G x)*scalarAt G.shiftDenominator (pairT zero x)) := by
  let u := scalarAt G.shiftNumerator (pairT zero x)
  let v := scalarAt G.shiftDenominator (pairT zero x)
  let q := quo (two*A*v) (succ (pred u))
  let c := quo (u+pred v) (succ (pred v))
  have hq : Γ ⊢[PRAAx] le (succ (pred u)*q) (two*A*v) := Division.mul_quo_le (.eqRefl _)
  have hq' : Γ ⊢[PRAAx] le (u*q) (two*A*v) :=
    le_congr (congrMul (succ_pred pos) (.eqRefl q)) (.eqRefl _) hq
  have hlt : Γ ⊢[PRAAx] lt (u+pred v) (succ (pred v)*succ c) := Division.lt_mul_succ_quo (.eqRefl _)
  have hcv0 : Γ ⊢[PRAAx] le u (succ (pred v)*c) := by ipra_le sl hlt
  have hcv : Γ ⊢[PRAAx] le u (v*c) :=
    le_congr (.eqRefl _) (congrMul (succ_pred hv1) (.eqRefl c)) hcv0
  have main : Γ ⊢[PRAAx] le (u*succ (two+q)) (two*(A+two*c)*v) := by
    ipra_le sl hq'+3*sl hcv+𝔞 v*𝔞 c
  exact main

theorem half_bound_at (b : PTm 2) (M y R i : PTm n) (h : Γ ⊢[PRAAx] halfBounded b M y R)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] bounded (halfPoint (inst2 b i y)) R one := by
  ipra_elim h at i with [hi] using [halfBounded]

/-- Half bounds at the stage datum `(T(x), x)` are half bounds of the restaged program at `x`. -/
theorem restage_half_bounded (T : PTm 1) (a : PTm 2) (M x R : PTm n)
    (h : Γ ⊢[PRAAx] halfBounded a M (pairT (scalarAt T x) x) R) :
    Γ ⊢[PRAAx] halfBounded (restage T a) M x R := by
  unfold halfBounded
  ipra_enter [hi] with [h] using [subst_halfBounded, subst_pairT, subst_scalarAt, subst_halfPoint,
    subst_bounded]
  rw [restage_at]
  exact half_bound_at a _ _ _ (var 0) h hi

/-- `v·b ≐ (2·v)·(b/2)`. -/
theorem turned_half_split (v b : PTm n) :
    Γ ⊢[PRAAx] qmul v b ≐ qmul (qmul (radiusPoint two one) v) (halfPoint b) := by
  unfold halfPoint
  ipra_gauss_eq using [radiusPoint, radiusNumerator]

theorem turned_fraction_point (ai bi v Un Ud Rh R : PTm n)
    (h : Γ ⊢[PRAAx] ai ≐ qmul v bi) (hUd : Γ ⊢[PRAAx] le one Ud)
    (hv : Γ ⊢[PRAAx] bounded v Un Ud) (hb : Γ ⊢[PRAAx] bounded (halfPoint bi) Rh one)
    (hR : Γ ⊢[PRAAx] le (Un*(two*Rh)) (R*Ud)) : Γ ⊢[PRAAx] bounded ai R one :=
  bounded_radius_mono _ ((two*Un)*Rh) ((one*Ud)*one) R one
    (positive_product _ _ (positive_product _ _ (le_refl one) hUd) (le_refl one)) (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) hR)
    (bound_congr (h.eqTrans (turned_half_split v bi)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product _ _ (two*Un) (one*Ud) Rh one (positive_product _ _ (le_refl one) hUd)
        (le_refl one)
        (bounded_product _ v two one Un Ud (le_refl one) hUd (radius_bounded two one (le_refl one))
          hv) hb))

/-- **`|v·b_i| ≤ R` on the node range** from `|v| ≤ Un/Ud`, `|b_i/2| ≤ Rh` and
`Un·(2·Rh) ≤ R·Ud`. -/
theorem turned_fraction_bounded (a b : PTm 2) (N x v Un Ud Rh R : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) (hUd : Γ ⊢[PRAAx] le one Ud)
    (hv : Γ ⊢[PRAAx] bounded v Un Ud) (hb : Γ ⊢[PRAAx] halfBounded b N x Rh)
    (hR : Γ ⊢[PRAAx] le (Un*(two*Rh)) (R*Ud)) :
    Γ ⊢[PRAAx] summandsBounded a N x R one := by
  unfold summandsBounded
  ipra_enter [hi] with [h, hUd, hv, hb, hR] using [subst_turnedTerms, subst_halfBounded,
    subst_bounded]
  exact turned_fraction_point _ _ _ _ _ _ _ (turned_term_at a b _ _ _ (var 0) h hi) hUd hv
    (half_bound_at b _ _ _ (var 0) hb hi) hR

/-- **The turned arguments of the head are bounded**: `|u(x)·a_i| ≤ R` for every
`i < windowAt G A x`, with `|u(x)| ≤ Un/Ud` and `Un·(2·(A + 2·⌈u₀/v₀⌉)) ≤ R·Ud`. -/
theorem head_arguments_bounded (G : Grid) (T u : PTm 1) (A x Un Ud R : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady G (pairT (scalarAt T x) x))
    (free : Γ ⊢[PRAAx] stageFree G (scalarAt T x) x)
    (offset : Γ ⊢[PRAAx] le (scalarAt G.offset (pairT (scalarAt T x) x)) (nodeDen G (pairT zero x)))
    (pos : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator (pairT zero x)))
    (hv1 : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator (pairT zero x)))
    (hUd : Γ ⊢[PRAAx] le one Ud) (hu : Γ ⊢[PRAAx] bounded (inst1 u x) Un Ud)
    (hR : Γ ⊢[PRAAx] le (Un*(two*(A+two*shiftCeil G x))) (R*Ud)) :
    Γ ⊢[PRAAx] summandsBounded (turnedArgument u (restage T (argumentBody G))) (windowAt G A x) x
      R one :=
  turned_fraction_bounded _ (restage T (argumentBody G)) _ x (inst1 u x) Un Ud
    (A+two*shiftCeil G x) R (turned_argument_terms u (restage T (argumentBody G)) _ x) hUd hu
    (restage_half_bounded T (argumentBody G) _ x _
      (head_half_bounded G A (scalarAt T x) x _ hs free offset (head_pay G A x pos hv1)))
    hR

#print axioms head_count_le
#print axioms head_floor
#print axioms head_half_bounded
#print axioms head_pay
#print axioms turned_fraction_bounded
#print axioms head_arguments_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadWindow
