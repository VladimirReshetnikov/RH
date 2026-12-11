import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTail

/-!
# The window side of the vertical chain for the head of the last real window

Notation of `VerticalMassFoot` and `FootHeadStart`: `Wf = footWeight g s₀ c T P`,
`bf = footArgument g s₀ c T P`, `N = footCount g s₀ c T P (x)` (the last real window), `Mh` a head
count program with `Mh(x) ≤ N`, `footHead g s₀ c T P tt` the head of the argument floor `32·tt(x)`.
The window of the vertical path is

  `vertWindow Wf (turnedArgument u bf) Mh Kp`,

the quadrature of the first `Mh(x)` nodes with the arguments `u(x)·b_i(x)`.

The value of the chart of the stage zero of this family at its centre is the sum of the weights of
the head (`VerticalDominationCentre.stage_zero_centre`). The weights are nonnegative reals, so that
sum is at most the sum of the weights of the whole window, which is the value of the last real
window at its centre and is at most `1 + Aq` (`VerticalMassFoot.foot_centre_bound`).

## Results

* `head_sum_bounded`: `|Σ_{i<N} W_i| ≤ Bn` gives `|Σ_{i<M} W_i| ≤ Bn` for `M ≤ N` and nonnegative
  real `W_i`;
* `head_centre_bound`: the same for the centre values of the stage-zero charts of
  `vertWindow W a Nw Kp` and `vertWindow W a Mh Kp`, `Mh(x) ≤ Nw(x)`;
* `mass_side_at_foot_head`: **the window side `AgreementChain.sideInputs` for the head**, any head
  count program `Mh ≤ N`: as `VerticalMassFoot.mass_side_at_foot`, with the bound `R` of the turned
  arguments asked on the first `Mh(x)` nodes only. The mass is `3·(1 + Aq)` as for the whole
  window;
* `head_arguments_of_guards`: `FootHeadWindow.head_arguments_bounded` with `stageFree`, `1 ≤ u₀`,
  `1 ≤ v₀` read from `gridGuards` and `sourceReady`;
* `mass_side_at_foot_window`: **the same for `Mh = footHead g s₀ c T P tt`**, with the bound of the
  turned arguments DERIVED: `|u(x)| ≤ Un/Ud` and
  `Un·(2·(32·tt(x) + 2·⌈u₀/v₀⌉)) ≤ R·Ud`, i.e. `R ≥ |u(x)|·(64·tt(x) + 4·⌈u₀/v₀⌉)`.

Not proved here (named hypotheses): `realAg`, `capQ`; `posW`, `posB`; `imaginary (u(x))`; `1 ≤ R`;
the degree equation `Kp(x) ≐ anchorDegree R q`; `Tv ≤ 2^q`; the payments `massPayments`; in the
last statement `32·tt(x) ≤ P(x)`, and `sourceReady` and `gridGuards` of the kernel grid at the stage
datum `(T(x), x)` (the second follows from the guards of the real continuation by
`FootHeadGuards.foot_head_guards`; the offset guard is `FootHeadGuards.foot_head_offset`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianPositiveRealArithmetic (positiveTerms positive_sum)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open RationalArgmin (transitive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady argumentBody)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPositiveLaplaceMoments (positive_prefix_order)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowAt gridGuards)
open ChartRecentringGuard (constantCap)
open SlackScheduleProgram (shiftCeil)
open NodeJoinMass (nodeJoinStage)
open WideTransformCharts (onDatum)
open FinitePolePilotNode (explicit_radius)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotDisk (innerAgreement real_of_bounded)
open ModelJoinProduct (productProgram)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open AnchorGermOverlap (anchorDegree)
open AgreementEndpointCentre (lastWindow lastPrecision centrePoint)
open AgreementChain (sideInputs)
open HeadGermStage (headHalf headedFactor)
open HeadGermCentre (lastDegree)
open VerticalWindowFamily (vertWindow vert_window_at)
open VerticalTurnArguments (turnedArgument turned_argument_terms turned_imaginary_positive)
open VerticalDominationCentre (stage_zero_centre)
open FootJoinRestage (restage footWeight footArgument footCount)
open FootJoinStart (footProduct)
open FootJoinHalf (innerCap)
open VerticalMassFamily (massPayments)
open VerticalMassCentre (mass_side_of_centre_three)
open VerticalMassFoot (foot_centre_bound)
open FootHeadWindow (headCount head_count_at head_count_le head_arguments_bounded)
open FootHeadStart (footHead)
open FootHeadGuards (foot_head_offset)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The sum of the weights of a head -/

/-- A bound of the sum of nonnegative real weights over `N` nodes bounds the sum over every
`M ≤ N` nodes. -/
theorem head_sum_bounded (W : PTm 2) (M N x Bn : PTm n) (hMN : Γ ⊢[PRAAx] le M N)
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (h : Γ ⊢[PRAAx] bounded (sum W N x) Bn one) :
    Γ ⊢[PRAAx] bounded (sum W M x) Bn one :=
  explicit_radius (sum W M x) (sum W M x) Bn one
    (positive_self_radius _ (positive_sum W M x (positive_terms_mono W M N x hMN posW))
      (sum_canonical W M x))
    (le_refl one)
    (transitive (positive_prefix_order W M N x hMN posW)
      (real_of_bounded (sum W N x) Bn (sum_canonical W N x) (positive_sum W N x posW) h))

/-- **The value of the first chart of the head family at its centre is bounded by a bound of the
value of the first chart of the whole family.** -/
theorem head_centre_bound (W a : PTm 2) (Nw Mh Kp : PTm 1) (q0 x Bn : PTm n)
    (hMN : Γ ⊢[PRAAx] le (inst1 Mh x) (inst1 Nw x))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn
      one) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Mh Kp) zero q0 x) centrePoint) Bn one := by
  rw [vert_window_at] at h0 ⊢
  exact bound_congr (stage_zero_centre W a Kp _ _ x).eqSymm (.eqRefl _) (.eqRefl _)
    (head_sum_bounded W _ _ x Bn hMN posW
      (bound_congr (stage_zero_centre W a Kp _ _ x) (.eqRefl _) (.eqRefl _) h0))

/-! ### The window side for a head -/

/-- **The window side of the vertical agreement chain for a head of the last real window**: the
mass is `3·(1 + Aq)`, and the turned arguments are bounded on the head only. -/
theorem mass_side_at_foot_head (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh Mh : PTm 1) (u Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q x Aq Tv Pv : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (hT : Γ ⊢[PRAAx] le Tv (pw two q))
    (hMN : Γ ⊢[PRAAx] le (inst1 Mh x) (inst1 (footCount g s₀ c T P) x))
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 u x))
    (rowsA : Γ ⊢[PRAAx] summandsBounded (turnedArgument u (footArgument g s₀ c T P))
      (inst1 Mh x) x R one)
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q (num 3*(one+Aq)) one Tv Pv x) :
    Γ ⊢[PRAAx] sideInputs
      (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P)) Mh Kp)
      (onDatum Kp) Aw D Tv Pv x :=
  mass_side_of_centre_three (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
    Mh Kp Aw D R q zero (one+Aq) one Tv Pv x hR (le_refl one) hK hT
    (positive_terms_mono _ _ _ x hMN posW) rowsA
    (turned_imaginary_positive _ (footArgument g s₀ c T P) _ x (inst1 u x)
      (turned_argument_terms u (footArgument g s₀ c T P) _ x) himag
      (positive_terms_mono _ _ _ x hMN posB))
    (head_centre_bound (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
      (footCount g s₀ c T P) Mh Kp zero x (one+Aq) hMN posW
      (foot_centre_bound g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh u Kp zero
        x Aq realAg capQ))
    pay

/-! ### The head of an argument floor -/

/-- `FootHeadWindow.head_arguments_bounded` with `stageFree`, `1 ≤ u₀` and `1 ≤ v₀` read from
`gridGuards` and `sourceReady` at the stage datum `(T(x), x)`. -/
theorem head_arguments_of_guards (G : Grid) (T u : PTm 1) (A x Un Ud R : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady G (pairT (scalarAt T x) x))
    (guards : Γ ⊢[PRAAx] gridGuards G A (scalarAt T x) x)
    (offset : Γ ⊢[PRAAx] le (scalarAt G.offset (pairT (scalarAt T x) x)) (nodeDen G (pairT zero x)))
    (hUd : Γ ⊢[PRAAx] le one Ud) (hu : Γ ⊢[PRAAx] bounded (inst1 u x) Un Ud)
    (hR : Γ ⊢[PRAAx] le (Un*(two*(A+two*shiftCeil G x))) (R*Ud)) :
    Γ ⊢[PRAAx] summandsBounded (turnedArgument u (restage T (argumentBody G))) (windowAt G A x) x
      R one :=
  head_arguments_bounded G T u A x Un Ud R hs guards.andE₁ offset
    (le_congr (.eqRefl _) guards.andE₁.andE₂.andE₁ guards.andE₂.andE₁)
    (le_congr (.eqRefl _) guards.andE₁.andE₂.andE₂ hs.andE₂.andE₂.andE₁) hUd hu hR

/-- **The window side of the vertical agreement chain for the head `footHead g s₀ c T P tt` of the
last real window**, with the bound of the turned arguments derived from the argument floor:
`R·Ud ≥ Un·(2·(32·tt(x) + 2·⌈u₀/v₀⌉))` for `|u(x)| ≤ Un/Ud`. -/
theorem mass_side_at_foot_window (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh : PTm 1) (u Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q x Aq Tv Pv Un Ud : PTm n)
    (realAg : Γ ⊢[PRAAx] innerAgreement (lastWindow g s₀ c T P x)
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μr ctrr degreeProgram)
            (headHalf wp bp Nh) (headHalf wm bm Nh)) (anchorFamily κr lamr))
        (scalarAt T x) (scalarAt P x) x)
      (lastPrecision T P x))
    (capQ : Γ ⊢[PRAAx] innerCap
      (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P (lastDegree T P x) x)
      Aq one)
    (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (hT : Γ ⊢[PRAAx] le Tv (pw two q))
    (hP : Γ ⊢[PRAAx] le (num 32*scalarAt tt x) (scalarAt P x))
    (hs : Γ ⊢[PRAAx] sourceReady (nodeJoinStage g s₀ c T P) (pairT (scalarAt T x) x))
    (guards : Γ ⊢[PRAAx] gridGuards (nodeJoinStage g s₀ c T P) (num 32*scalarAt tt x)
      (scalarAt T x) x)
    (posW : Γ ⊢[PRAAx] positiveTerms (footWeight g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (posB : Γ ⊢[PRAAx] positiveTerms (footArgument g s₀ c T P) (inst1 (footCount g s₀ c T P) x) x)
    (himag : Γ ⊢[PRAAx] imaginary (inst1 u x))
    (hUd : Γ ⊢[PRAAx] le one Ud) (hu : Γ ⊢[PRAAx] bounded (inst1 u x) Un Ud)
    (hRu : Γ ⊢[PRAAx] le
      (Un*(two*(num 32*scalarAt tt x+two*shiftCeil (nodeJoinStage g s₀ c T P) x))) (R*Ud))
    (pay : Γ ⊢[PRAAx] massPayments Aw D R q (num 3*(one+Aq)) one Tv Pv x) :
    Γ ⊢[PRAAx] sideInputs
      (vertWindow (footWeight g s₀ c T P) (turnedArgument u (footArgument g s₀ c T P))
        (footHead g s₀ c T P tt) Kp)
      (onDatum Kp) Aw D Tv Pv x := by
  have rows : Γ ⊢[PRAAx] summandsBounded (turnedArgument u (footArgument g s₀ c T P))
      (inst1 (headCount (nodeJoinStage g s₀ c T P) tt) x) x R one := by
    rw [head_count_at]
    exact head_arguments_of_guards (nodeJoinStage g s₀ c T P) T u _ x Un Ud R hs guards
      (foot_head_offset g s₀ c T P (scalarAt T x) x) hUd hu hRu
  exact mass_side_at_foot_head g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh
    (footHead g s₀ c T P tt) u Kp Aw D R q x Aq Tv Pv realAg capQ hR hK hT
    (head_count_le (nodeJoinStage g s₀ c T P) (constantCap c) T P tt x hP) posW posB himag rows pay

#print axioms head_sum_bounded
#print axioms head_centre_bound
#print axioms mass_side_at_foot_head
#print axioms head_arguments_of_guards
#print axioms mass_side_at_foot_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadMass
