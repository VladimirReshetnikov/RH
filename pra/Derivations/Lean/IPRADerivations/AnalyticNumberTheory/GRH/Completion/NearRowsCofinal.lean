import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction

/-!
# The near rows of the Laplace quadrature from the cofinal near bound, up to retiming

`PrimeRemainderDyadicLaplaceQuadrature.positive_grid` needs `nearRows g N x`: the near power bound
for the ONE arithmetic source and the ONE pair of centres stored in the grid `g`, at the integer
cutoff of every node `i < N` (see `NearRowsNodes`). The cofinal near bound
`PrimeRemainderCofinalPlaces.near_bound_with_computed_places`, in its scalar form
`TerminalScalarReduction.near_bound_of_scalar`, gives the near power bound at a cutoff `n` for the
source `nearSource (atNear s n t) n` and the centres of `originalSource (atNear s n t)`. This module
connects the two and isolates what does not match.

## The two statements live over different inputs

The cofinal bound is a derivation in one free variable, for an arbitrary cutoff TERM `n : PTm 1`.
A node cutoff depends on the node index, which is bound in `nearRows`. The cutoff therefore has to
be a coordinate of the input: the bound is used at the packed input `z = (k, x)` with
`n := fstT (var 0)` (`cutoffCoordinate`), under a guard formula `G` in the variable `z`, and then
substituted at `z := (k_i, x)` for the node cutoffs `k_i`. This is the same reading as
`PrimeRemainderWindowIntegerSmoothing.atCutoff`. The inputs `s : Inputs` and the exponent `t` are
programs of `z`; in an application they read the datum from the second coordinate.

* `packed_near_bound`: the cofinal bound at the cutoff coordinate, in the context `[G]`;
* `moving_power_at`: its instance at any packed input `(k, x)` in any context that derives the
  guard there. The result `movingPower s t k x` is the near power bound for the MOVING source
  `movingSource s t = nearSource (atNear s (fstT z) t) (fstT z)` and the moving centres
  `movingNeg s t`, `movingPos s t`, all of them programs of `z = (k, x)`.

## The retiming gap is real

`atNear s n t` replaces the scale of the configuration by `2 ^ ⌊blog n / (62501 + 214 t)⌋`
(`PrimeRemainderAdmissibleScale.chosenNearScale`). Everything that
`PrimeRemainderPairedSourceConfiguration.originalSource` computes from the scale changes with it:

* the harmonic mesh `mesh (laterLogClock …)` of the Mangoldt weights and of the logarithm term;
* the factorial horizon `harmonicHorizon` (the common denominator `H!` of the weights, of the
  logarithm and of the centre);
* the centre stage `centerStage`, hence the centre pair `centerNeg`, `centerPos`, which is the
  rounding of the centre observation of that stage to the denominator `H!`.

The twist and the modulus do not change (`moving_fields`). The grid reads its mesh, horizon and
centres from the datum `x` alone, so for one grid they have one value at all nodes, while the
moving ones are functions of `(k, x)`. The remainder numerators depend on these values (the weights
`Lam wt j (M, H!)` and `logNum M H! k` are floor sums at the mesh `M`), so the two near power
bounds are different formulas with, in general, different truth conditions.

The gap is stated as ONE named hypothesis, `retiming g s t N x`: at every node `i < N`, the moving
bound at `(k_i, x)` implies the grid bound at `k_i`.

* `node_rows_of_cofinal`, `near_rows_of_cofinal`: `nearRows g N x` (the literal formula) from the
  hypotheses of the cofinal bound in the context `[G]`, the guard at the nodes, the cap
  `k_N ≤ cutoff(x)`, and `retiming`;
* `positive_grid_of_cofinal`: the consumer `positive_grid` applied to it.

## What kind of gap it is

(i) Inside one scale block, that is for node cutoffs with the same `⌊blog k / (62501 + 214 t)⌋`,
the moving mesh, horizon and centres are computed from one scale value. If the grid is built from
the configuration of that block, `retiming` is the bookkeeping statement
`NearRowsRetiming.agreement` (six equations between field values and one between exponents) and
`NearRowsRetiming.retiming_of_agreement` closes it. Those equations are derived in
`NearRowsBlockGrid.agreement_rows_on_block`, which imports this module, and not here: they
need the configuration tower of `originalSource` to commute with substitution of the packed input
and to respect a provable equality of scales. The readback lemmas that exist
(`PrimeRemainderSharedSourceStages.later_coarse_at`,
`PrimeRemainderWindowFloorReadiness.floor_log_stage_at`,
`PrimeRemainderSharedHarmonicHorizon.common_horizon_at`) read single stages and not the mesh, the
horizon or the centre of `originalSource`.

(ii) Across scale blocks, or for a grid whose mesh, horizon or centre stage differ from those of
the block, `retiming` is a quantitative comparison between two smoothed remainders at the same
cutoff, twist and modulus and different smoothing parameters:
`D_W · (P_g ∸ M_g) ≤ D_g · (P_W ∸ M_W)` up to an error that the difference of the two exponents has
to absorb (`NearRowsRetiming.retiming_of_domination` is the case without error). The existing
cofinality lemmas (`PrimeRemainderCenterCofinality.centers_at_precision`,
`PrimeRemainderPrincipalCenterCofinality.derivatives_at_precision`,
`PrimeRemainderRetainedCenterCofinality.derivatives_at_precision`) compare two centre OBSERVATIONS at
late stages to one dyadic unit; they would supply the centre term of such a comparison. No lemma
compares the weights `Lam wt j (M, H!)` or `logNum M H! k` at two meshes or two horizons, so this
case needs new analysis.

Not proved here: the scalar inequality `scalarAtCutoff` (the hypothesis of
`near_bound_of_scalar`), the two source guards, the cutoff floor and `1 ≤ M` in the context `[G]`;
the guard at the nodes; the cap; and `retiming`. All are explicit hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms)
open NearRowsNodes
  (nearPower nodePower nodeRows near_power_cutoff_congr near_rows_of_node_rows subst_nearPower)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderDyadicLaplaceQuadrature
  (Grid argumentBody integerCutoff nearRows positive_grid sourceReady weightBody)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalScalarReduction (leftAmount lossUnit near_bound_of_scalar rightAmount)

/-! ### The cofinal bound at the cutoff coordinate of a packed input -/

/-- The cutoff coordinate of the packed input `(cutoff, datum)`. -/
def cutoffCoordinate : PTm 1 := fstT (var 0)

/-- The configuration of the cofinal near bound at the cutoff coordinate. -/
def movingConfig (s : Inputs) (t : PTm 1) : Inputs := atNear s cutoffCoordinate t

/-- The arithmetic source of the cofinal near bound at the cutoff coordinate. Its mesh and its
horizon are programs of the whole packed input. -/
def movingSource (s : Inputs) (t : PTm 1) : SmoothingData :=
  nearSource (movingConfig s t) cutoffCoordinate

/-- The negative centre part of the cofinal near bound at the cutoff coordinate. -/
def movingNeg (s : Inputs) (t : PTm 1) : PTm 1 :=
  (originalSource (movingConfig s t) s.leftModulus).centerNeg

/-- The positive centre part of the cofinal near bound at the cutoff coordinate. -/
def movingPos (s : Inputs) (t : PTm 1) : PTm 1 :=
  (originalSource (movingConfig s t) s.leftModulus).centerPos

/-- The twist, the modulus and the cutoff of the moving source are those of the inputs. -/
theorem moving_fields (s : Inputs) (t : PTm 1) :
    (movingSource s t).twist = s.twist ∧ (movingSource s t).modulus = s.leftModulus ∧
      (movingSource s t).cutoff = cutoffCoordinate :=
  ⟨rfl,rfl,rfl⟩

/-- The scalar inequality `T ≤ W + 10·U` of `TerminalScalarReduction.near_bound_of_scalar` at the
cutoff coordinate. -/
def scalarAtCutoff (s : Inputs) (t M : PTm 1) : Fm PTm 1 :=
  let n := cutoffCoordinate
  let config := atNear s n t
  let u := length (fixedPlaces s n t)
  let c := totalPlaceCount n
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus n
  le (leftAmount config u c n (nearRank n) (logDenominator M N))
    (rightAmount config u c n (nearRank n) (logDenominator M N)+
      num 10*lossUnit config u c n (logNumerator M q N))

/-- The cofinal near bound at the cutoff coordinate, under a guard `G` on the packed input. -/
theorem packed_near_bound (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M) :
    [G] ⊢[PRAAx] nearPower (movingSource s t) cutoffCoordinate t (var 0)
      (scalarAt (movingNeg s t) (var 0)) (scalarAt (movingPos s t) (var 0)) :=
  near_bound_of_scalar s cutoffCoordinate t M srcF srcG large hM scalar

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The near power bound of the moving source at the packed input `(k, x)`. -/
def movingPower (s : Inputs) (t : PTm 1) (k x : PTm n) : Fm PTm n :=
  nearPower (movingSource s t) k (scalarAt t (pairT k x)) (pairT k x)
    (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x))

/-- **The cofinal near bound at an arbitrary packed input.** In any context that derives the guard
at `(k, x)`, the moving source satisfies its near power bound at the cutoff `k`. -/
theorem moving_power_at (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x)) :
    Γ ⊢[PRAAx] movingPower s t k x := by
  have moved := (packed_near_bound s t M G srcF srcG large hM scalar).subst (fun _ => pairT k x)
  simp only [subst_nearPower,subst_scalarAt,Syn.subst_var,cutoffCoordinate,subst_fstT] at moved
  have packed : [G.subst (fun _ => pairT k x)] ⊢[PRAAx]
      nearPower (movingSource s t) (fstT (pairT k x)) (scalarAt t (pairT k x)) (pairT k x)
        (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x)) := moved
  have opened : Γ ⊢[PRAAx] (G.subst (fun _ => pairT k x) ⟶
      nearPower (movingSource s t) (fstT (pairT k x)) (scalarAt t (pairT k x)) (pairT k x)
        (scalarAt (movingNeg s t) (pairT k x)) (scalarAt (movingPos s t) (pairT k x))) :=
    (Prf.impI packed).ofNil
  exact near_power_cutoff_congr _ _ _ _ _ _ _ (fst_pair k x) (opened.impE guard)

/-! ### The retiming hypothesis and the near rows -/

/-- The guard of the cofinal bound at the packed input of every node of the window. -/
def guardRows (g : Grid) (G : Fm PTm 1) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    G.subst (fun _ => pairT (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x)))

/-- **The retiming hypothesis.** At every node `i < N` with integer cutoff `k_i`, the near power
bound of the moving source at the packed input `(k_i, x)` implies the near power bound of the fixed
source of the grid at the cutoff `k_i`.

The two bounds are at the same cutoff `k_i`, the same twist and, when the grid reads the left
modulus of `s`, the same modulus. They differ in four quantities, which on the moving side are
programs of `(k_i, x)` through the scale `2 ^ ⌊blog k_i / (62501 + 214 t)⌋` of
`atNear s k_i t`, and on the grid side programs of `x` alone:

* the harmonic mesh: `(movingSource s t).mesh` against `g.source.mesh`;
* the factorial horizon: `(movingSource s t).horizon` against `g.source.horizon`;
* the centre pair, computed at the centre stage of the moving configuration and rounded to its
  horizon: `movingNeg s t`, `movingPos s t` against `g.centerNeg`, `g.centerPos`;

and in the exponent, `t` at `(k_i, x)` against `nearOrder(x) + 1`. With `D`, `P`, `M` the remainder
denominator and signed numerators on each side, a sufficient comparison is
`D_W · (P_g ∸ M_g) ≤ D_g · (P_W ∸ M_W)` at equal exponents
(`NearRowsRetiming.retiming_of_domination`); with an error term in that comparison, the moving
exponent has to exceed the exponent of the grid by enough to absorb it. -/
def retiming (g : Grid) (s : Inputs) (t : PTm 1) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    movingPower s t (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) ⟶
      nodePower g (var 0) (Syn.shift x))

/-- The power bound at every node from the cofinal near bound and the retiming hypothesis. -/
theorem node_rows_of_cofinal (g : Grid) (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (N x : PTm n)
    (guard : Γ ⊢[PRAAx] guardRows g G N x)
    (retime : Γ ⊢[PRAAx] retiming g s t N x) : Γ ⊢[PRAAx] nodeRows g N x := by
  refine .allI (.impI ?_)
  have index : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    Prf.hyp0
  have moving := moving_power_at s t M G srcF srcG large hM scalar
    (integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x) (guard.allOpen.wk.impE index)
  exact (retime.allOpen.wk.impE index).impE moving

/-- **The near rows from the cofinal near bound.** The hypotheses of
`TerminalScalarReduction.near_bound_of_scalar` at the cutoff coordinate under a guard `G`, the guard
at every node, the cap on the last node cutoff and the retiming hypothesis give the literal formula
`nearRows g N x`. -/
theorem near_rows_of_cofinal (g : Grid) (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff g N x) (scalarAt g.source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows g G N x)
    (retime : Γ ⊢[PRAAx] retiming g s t N x) : Γ ⊢[PRAAx] nearRows g N x :=
  near_rows_of_node_rows g N x cap
    (node_rows_of_cofinal g s t M G srcF srcG large hM scalar N x guard retime)

/-- The positivity of the quadrature terms, with the near rows supplied by the cofinal bound. -/
theorem positive_grid_of_cofinal (g : Grid) (s : Inputs) (t M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : [G] ⊢[PRAAx] source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff s t M)
    (N x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g x)
    (cap : Γ ⊢[PRAAx] le (integerCutoff g N x) (scalarAt g.source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows g G N x)
    (retime : Γ ⊢[PRAAx] retiming g s t N x) :
    Γ ⊢[PRAAx] positiveTerms (weightBody g) N x ⋏ positiveTerms (argumentBody g) N x :=
  positive_grid g N x ready
    (near_rows_of_cofinal g s t M G srcF srcG large hM scalar N x cap guard retime)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCofinal
