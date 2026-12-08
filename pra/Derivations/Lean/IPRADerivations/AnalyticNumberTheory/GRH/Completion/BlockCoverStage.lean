import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCongruence

/-!
# The near rows of the stage family are the near rows of its base grid

`ActualScheduleFamily.stageGrid g₀` is the grid of the staged continuation: at the stage datum
`(t, x)` every field program reads the base datum `x`, except the kernel exponent, which also reads
the stage `t`. The staged continuation (`ActualScheduleAssembly`) needs, at every stage datum, the
density inputs `sourceReady (stageGrid g₀) (t, x)` and `nearRows (stageGrid g₀) N (t, x)`. The
first is `ActualScheduleFamily.source_ready_stage`. This module derives the second.

## What `nearRows g N (t, x)` reads

For a grid `g` and a datum `y`, the row `nearAt g i y` consists of

* the node cutoff `k = integerCutoff g i y`, which reads `gridClock(y)` and `offset(y)`;
* the cap `k ≤ source.cutoff(y)`;
* the near power bound of the source `atCutoff g.source` at the packed input `(k, y)`, with the
  exponent `nearOrder(y) + 1` and the centres `centerNeg(y)`, `centerPos(y)`. The field programs of
  `atCutoff g.source` read the twist, the modulus, the mesh and the horizon of `g.source` at the
  SECOND coordinate of the packed input and the cutoff at the first.

For `g = stageGrid g₀` and `y = (t, x)` the packed input is `(k, (t, x))`. The fields of
`(stageGrid g₀).source` are `atDatum f`, which read the second coordinate of `(t, x)`, so the five
field values are those of `atCutoff g₀.source` at `(k', x)` with `k' = integerCutoff g₀ i x`, and
`k = k'` provably. The stage `t` and the kernel programs do not occur in the row.

## Results (arbitrary terms, arbitrary context)

* `node_den_stage`, `integer_cutoff_stage`: the dyadic denominator and the node cutoffs of the stage
  grid at `(t, x)` are those of the base grid at `x`;
* `near_at_stage`: `nearAt g₀ i x` gives `nearAt (stageGrid g₀) i (t, x)`;
* `near_rows_stage`: `nearRows g₀ N x` gives `nearRows (stageGrid g₀) N (t, x)`, for every stage
  term `t`;
* `subst_nearAt`, `subst_nearRows`: `nearAt` and `nearRows` commute with substitution, so that a
  derivation of near rows can be carried under a binder.

Not proved here: nothing is assumed beyond the displayed hypothesis `nearRows g₀ N x`. The converse
direction is not stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open ActualScheduleFamily (atDatum at_stage stageGrid)
open NearRowsCongruence (near_power_congr)
open NearRowsNodes (nearPower near_at_read nodePower subst_cutoffPower subst_integerCutoff)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nearAt nearRows nodeDen nodeNum)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Substitution -/

/-- A near row commutes with substitution. -/
theorem subst_nearAt {m : ℕ} (σ : Fin n → PTm m) (g : Grid) (i x : PTm n) :
    (nearAt g i x).subst σ = nearAt g (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [near_at_read, nodePower, Fm.subst_and, subst_le, subst_integerCutoff, subst_scalarAt,
    subst_cutoffPower]

/-- The near rows commute with substitution. -/
theorem subst_nearRows {m : ℕ} (σ : Fin n → PTm m) (g : Grid) (N x : PTm n) :
    (nearRows g N x).subst σ = nearRows g (Syn.subst σ N) (Syn.subst σ x) := by
  simp [nearRows, subst_nearAt, subst_up_shift', subst_lt]

/-! ### The nodes of the stage grid -/

/-- The dyadic denominator of the stage grid at `(t, x)` is that of the base grid at `x`. -/
theorem node_den_stage (g₀ : Grid) (t x : PTm n) :
    Γ ⊢[PRAAx] nodeDen (stageGrid g₀) (pairT t x) ≐ nodeDen g₀ x :=
  congrAp2 powF (at_stage g₀.gridClock t x) (.eqRefl two)

/-- The node cutoffs of the stage grid at `(t, x)` are those of the base grid at `x`. -/
theorem integer_cutoff_stage (g₀ : Grid) (i t x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff (stageGrid g₀) i (pairT t x) ≐ integerCutoff g₀ i x := by
  have den := node_den_stage (Γ := Γ) g₀ t x
  have off : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).offset (pairT t x) ≐ scalarAt g₀.offset x :=
    at_stage g₀.offset t x
  have numer : Γ ⊢[PRAAx] nodeNum (stageGrid g₀) i (pairT t x) ≐ nodeNum g₀ i x :=
    congrAdd den (congrAdd off (.eqRefl i))
  exact congrSucc (congrAp2 quoF numer den)

/-! ### The near rows -/

/-- **One near row of the stage grid.** The row of the base grid at the datum `x` gives the row of
the stage grid at the stage datum `(t, x)`. -/
theorem near_at_stage (g₀ : Grid) (i t x : PTm n) (h : Γ ⊢[PRAAx] nearAt g₀ i x) :
    Γ ⊢[PRAAx] nearAt (stageGrid g₀) i (pairT t x) := by
  let y := pairT t x
  let k := integerCutoff g₀ i x
  let k' := integerCutoff (stageGrid g₀) i y
  have hk : Γ ⊢[PRAAx] k ≐ k' := (integer_cutoff_stage g₀ i t x).eqSymm
  have field (f : PTm 1) : Γ ⊢[PRAAx] scalarAt (scalarAt f (sndT (var 0))) (pairT k x) ≐
      scalarAt (scalarAt (atDatum f) (sndT (var 0))) (pairT k' y) :=
    (at_cutoff_field f k x).eqTrans
      ((at_cutoff_field (atDatum f) k' y).eqTrans (at_stage f t x)).eqSymm
  have cut : Γ ⊢[PRAAx] scalarAt (atCutoff g₀.source).cutoff (pairT k x) ≐
      scalarAt (atCutoff (stageGrid g₀).source).cutoff (pairT k' y) :=
    (at_cutoff_value g₀.source k x).eqTrans
      (hk.eqTrans (at_cutoff_value (stageGrid g₀).source k' y).eqSymm)
  have cap : Γ ⊢[PRAAx] le k' (scalarAt (stageGrid g₀).source.cutoff y) :=
    le_congr hk (at_stage g₀.source.cutoff t x).eqSymm h.andE₁
  have base : Γ ⊢[PRAAx] nearPower (atCutoff g₀.source) k (succ (scalarAt g₀.nearOrder x))
      (pairT k x) (scalarAt g₀.centerNeg x) (scalarAt g₀.centerPos x) := h.andE₂
  have power : Γ ⊢[PRAAx] nearPower (atCutoff (stageGrid g₀).source) k'
      (succ (scalarAt (stageGrid g₀).nearOrder y)) (pairT k' y)
      (scalarAt (stageGrid g₀).centerNeg y) (scalarAt (stageGrid g₀).centerPos y) :=
    near_power_congr (atCutoff g₀.source) (atCutoff (stageGrid g₀).source) k k'
      (succ (scalarAt g₀.nearOrder x)) (succ (scalarAt (stageGrid g₀).nearOrder y))
      (pairT k x) (pairT k' y)
      (scalarAt g₀.centerNeg x) (scalarAt (stageGrid g₀).centerNeg y)
      (scalarAt g₀.centerPos x) (scalarAt (stageGrid g₀).centerPos y)
      (field g₀.source.twist) (field g₀.source.modulus) cut (field g₀.source.mesh)
      (field g₀.source.horizon) hk (congrSucc (at_stage g₀.nearOrder t x).eqSymm)
      (at_stage g₀.centerNeg t x).eqSymm (at_stage g₀.centerPos t x).eqSymm base
  exact .andI cap power

/-- **The near rows of the stage grid.** The near rows of the base grid `g₀` at the datum `x` are
the near rows of `stageGrid g₀` at every stage datum `(t, x)`, for the same window. -/
theorem near_rows_stage (g₀ : Grid) (N t x : PTm n) (h : Γ ⊢[PRAAx] nearRows g₀ N x) :
    Γ ⊢[PRAAx] nearRows (stageGrid g₀) N (pairT t x) := by
  have index : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    Prf.hyp0
  have row := near_at_stage g₀ (var 0) (Syn.shift t) (Syn.shift x) (h.allOpen.wk.impE index)
  have read : Syn.shift (pairT t x) = pairT (Syn.shift t) (Syn.shift x) := by
    simp only [Syn.shift, subst_pairT]
  have moved : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      nearAt (stageGrid g₀) (var 0) (Syn.shift (pairT t x)) := by
    rw [read]
    exact row
  exact .allI (.impI moved)

#print axioms near_at_stage
#print axioms near_rows_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverStage
