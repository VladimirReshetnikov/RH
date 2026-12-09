import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpPole

/-!
# The anchored quadrature: arguments and kernels measured from an anchor `2^r b`

Notation of `PrimeRemainderDyadicLaplaceQuadrature`: at the datum `x` the grid `g` has the dyadic
clock `v`, the dyadic denominator `b = 2^v`, the offset `o`, the log clock `p`, the nodes
`n_i = b + o + i`, the density `ρ_i` at the real point `n_i/b`, the kernel
`κ_i = sample(q, n_i, b, j, w) ≈ (b/n_i)^(j/w)` and the Taylor argument
`a_i = (u/v') · logPoint(n_i, b, m, H) ≈ (u/v') ln(n_i/b)`, `m = 4 · 2^(p∸v)`.

## The anchor

For a program `r` of the datum the **anchor** is `2^r b = 2^(v+r)`.

* `anchorGrid g r`: `g` with the dyadic clock `v + r` and the offset `(o + b) ∸ 2^(v+r)`. Its
  nodes are the nodes of `g` (`anchor_node_num`, when `2^(v+r) ≤ b + o`), and its kernels and
  Taylor arguments are those measured from the anchor: `sample(q, n_i, 2^r b, j, w)` and
  `(u/v') · logPoint(n_i, 2^r b, m', H)` with the mesh `m' = 4 · 2^(p∸(v+r))` (so `2^r b · m' = b · m`
  when `v + r ≤ p`). All other programs (source, clocks, kernel exponent, shift) are those of `g`.
* `anchorRoom g r x`: `2^r b ≤ b + o ≤ 2 · 2^r b`, the anchor lies at most one doubling below the
  first node; then the offset of the anchored grid is at most its denominator
  (`anchor_offset_room`), the guard `offsetRoom` of the continuation chain, now relative to the
  anchor.
* `clockRoom g r x`: `v + r ≤ p`; with `sourceReady g x` it gives `sourceReady (anchorGrid g r) x`
  (`anchor_source_ready`).

## The split weight

The density of the anchored grid would be read at `n_i/(2^r b)`, a different real point, where no
near bound is available. The anchored quadrature therefore keeps the density (and the Jacobian
`1/n_i`) of `g` and takes only the kernel and the argument from the anchored grid:

* `splitWeight gd gk i x = ρ_i(gd) · (1/n_i(gd)) · κ_i(gk)` (`splitWeight g g` is the weight of `g`
  by definition, `split_self`);
* `split_positive_grid`: the split weights and the arguments of `gk` are nonnegative reals on the
  window `N` from `sourceReady gd`, `nearRows gd N` and `1 ≤ v'(gk)`: positivity reads the near rows
  only through the density, the kernel and the argument are positive for every denominator;
* the anchored stage family: `anchoredStage g r = stageGrid (anchorGrid g r)` (the kernel exponent
  drops by `u/(2v')` per stage), with the weight body
  `anchoredWeightBody g r = splitWeightBody (stageGrid g) (anchoredStage g r)` and the argument body
  `argumentBody (anchoredStage g r)`; `anchored_positive_grid` from the density inputs
  `sourceReady (stageGrid g) (t,x)`, `nearRows (stageGrid g) N (t,x)` of the unanchored stage family.
* `base_ready_of_stage`: `sourceReady g x` from `sourceReady (stageGrid g) (t,x)`.

Mathematically the transform of the anchored stage `t` is the transform of `g` multiplied by the
entire zero-free factor `2^(r σ_t) e^(-a_* z)`, `a_* = (u/v') r ln 2` the argument of the anchor.

Not proved here: nothing is assumed beyond the displayed hypotheses (`anchorRoom`, `clockRoom`,
`sourceReady`, `nearRows`, `1 ≤ v'`). The anchored stage family is not a `Grid`: its weight is
not of the form `weight g'` for any grid `g'` (the density and the kernel read different
denominators), so the existing pole chain, stated for `weightBody (stageGrid g₀)`, does not apply to
it as it stands.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply positiveTerms)
open GaussianRationalHorner (qmul)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum meshScale integerCutoff density kernel
  weight argument argumentBody argument_body_at nearAt nearRows sourceReady subst_sourceReady)
open PrimeRemainderDyadicLaplaceLogNode (log_positive)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_stage)
open NodeArgumentsHarmonic (offsetRoom)
open KernelExpWeights (density_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The anchored grid -/

/-- **The anchored grid**: `g` with the dyadic clock `v + r` and the offset `(o + 2^v) ∸ 2^(v+r)`.
Its nodes are those of `g`; its kernels and arguments are measured from the anchor `2^(v+r)`. -/
def anchorGrid (g : Grid) (r : PTm 1) : Grid :=
  { g with
    gridClock := g.gridClock+r
    offset := monus (g.offset+pw two g.gridClock) (pw two (g.gridClock+r)) }

theorem anchor_clock_at (g : Grid) (r : PTm 1) (x : PTm n) :
    scalarAt (anchorGrid g r).gridClock x = scalarAt g.gridClock x+scalarAt r x := by
  simp [anchorGrid, scalarAt]

theorem anchor_den_at (g : Grid) (r : PTm 1) (x : PTm n) :
    nodeDen (anchorGrid g r) x = pw two (scalarAt g.gridClock x+scalarAt r x) := by
  simp [nodeDen, anchorGrid, scalarAt, unit]

theorem anchor_offset_at (g : Grid) (r : PTm 1) (x : PTm n) :
    scalarAt (anchorGrid g r).offset x =
      monus (scalarAt g.offset x+pw two (scalarAt g.gridClock x)) (pw two (scalarAt g.gridClock x+scalarAt r x)) := by
  simp [anchorGrid, scalarAt]

/-- The anchor lies at most one doubling below the first node: `2^(v+r) ≤ o + 2^v ≤ 2 · 2^(v+r)`. -/
def anchorRoom (g : Grid) (r : PTm 1) (x : PTm n) : Fm PTm n :=
  le (pw two (scalarAt g.gridClock x+scalarAt r x)) (scalarAt g.offset x+pw two (scalarAt g.gridClock x)) ⋏
  le (scalarAt g.offset x+pw two (scalarAt g.gridClock x)) (two*pw two (scalarAt g.gridClock x+scalarAt r x))
ipra_subst anchorRoom [subst_scalarAt]

/-- The log clock is at least the clock of the anchor: `v + r ≤ p`. -/
def clockRoom (g : Grid) (r : PTm 1) (x : PTm n) : Fm PTm n :=
  le (scalarAt g.gridClock x+scalarAt r x) (scalarAt g.logClock x)
ipra_subst clockRoom [subst_scalarAt]

/-- The nodes of the anchored grid are the nodes of `g` when the anchor is below the first node. -/
theorem anchor_node_num (g : Grid) (r : PTm 1) (i x : PTm n)
    (h : Γ ⊢[PRAAx] le (pw two (scalarAt g.gridClock x+scalarAt r x))
      (scalarAt g.offset x+pw two (scalarAt g.gridClock x))) :
    Γ ⊢[PRAAx] nodeNum (anchorGrid g r) i x ≐ nodeNum g i x := by
  let A := pw two (scalarAt g.gridClock x+scalarAt r x)
  let V := pw two (scalarAt g.gridClock x)
  let o := scalarAt g.offset x
  let m := monus (o+V) A
  have e : Γ ⊢[PRAAx] o+V ≐ A+m := eq_add_of_le h
  show Γ ⊢[PRAAx] nodeDen (anchorGrid g r) x+(scalarAt (anchorGrid g r).offset x+i) ≐ V+(o+i)
  rw [anchor_den_at, anchor_offset_at]
  have r1 : Γ ⊢[PRAAx] A+(m+i) ≐ (A+m)+i := by ipra_ring
  have r2 : Γ ⊢[PRAAx] (o+V)+i ≐ V+(o+i) := by ipra_ring
  exact r1.eqTrans ((congrAdd e.eqSymm (.eqRefl i)).eqTrans r2)

/-- **The offset guard relative to the anchor**: `o' ≤ b'` for the anchored grid. -/
theorem anchor_offset_room (g : Grid) (r : PTm 1) (x : PTm n) (h : Γ ⊢[PRAAx] anchorRoom g r x) :
    Γ ⊢[PRAAx] offsetRoom (anchorGrid g r) x := by
  unfold offsetRoom
  rw [anchor_offset_at, anchor_den_at]
  exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) h.andE₂)

/-- The source of the anchored grid is ready when the source of `g` is and `v + r ≤ p`. -/
theorem anchor_source_ready (g : Grid) (r : PTm 1) (x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hc : Γ ⊢[PRAAx] clockRoom g r x) : Γ ⊢[PRAAx] sourceReady (anchorGrid g r) x := by
  unfold sourceReady
  rw [anchor_clock_at]
  exact .andI hc hs.andE₂

/-! ### The split weight -/

/-- The weight with the density and the Jacobian of `gd` and the kernel of `gk`. -/
def splitWeight (gd gk : Grid) (i x : PTm n) : PTm n :=
  qmul (density gd i x) (qmul (radiusPoint one (nodeNum gd i x)) (kernel gk i x))

def splitWeightBody (gd gk : Grid) : PTm 2 := splitWeight gd gk (var 0) (var 1)

theorem split_self (g : Grid) (i x : PTm n) : splitWeight g g i x = weight g i x := rfl

theorem split_weight_body_at (gd gk : Grid) (i x : PTm n) :
    inst2 (splitWeightBody gd gk) i x = splitWeight gd gk i x := by
  simp [inst2,splitWeightBody,splitWeight,density,kernel,nodeDen,nodeNum,integerCutoff,meshScale,subst_scalarAt,
    PrimeRemainderPositiveLaplaceDensity.densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,
    PrimeRemainderFractionalCenteredBound.fractionalPos,PrimeRemainderFractionalCenteredBound.fractionalNeg,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.meshFactor,PrimeRemainderDyadicCutoffBound.rightCutoff,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.data,PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

/-- One split weight is a nonnegative real under the source and the near row of `gd`. -/
theorem split_positive_row (gd gk : Grid) (i x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd x)
    (hn : Γ ⊢[PRAAx] nearAt gd i x) : Γ ⊢[PRAAx] positive (splitWeight gd gk i x) := by
  have hd := density_positive gd i x hs hn
  have ha : Γ ⊢[PRAAx] le one (nodeNum gd i x) := le_trans (unit_positive _) (le_add_right _ _)
  have jac := actual_positive_fraction one (nodeNum gd i x) ha
  have exp : Γ ⊢[PRAAx] positive (kernel gk i x) :=
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive (scalarAt gk.kernelClock x)
      (nodeNum gk i x) (nodeDen gk x) (scalarAt gk.kernelNumerator x) (scalarAt gk.kernelDenominator x)
  exact positive_multiply _ _ hd (positive_multiply _ _ jac exp)

/-- One argument is a nonnegative real when the shift denominator is positive. -/
theorem argument_positive_row (g : Grid) (i x : PTm n) (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] positive (argument g i x) :=
  positive_multiply _ _ (actual_positive_fraction _ _ hv) (log_positive _ _ _ _)

/-- **Positivity of the split quadrature** on the window `N`. -/
theorem split_positive_grid (gd gk : Grid) (N x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd x)
    (hn : Γ ⊢[PRAAx] nearRows gd N x) (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (splitWeightBody gd gk) N x ⋏ positiveTerms (argumentBody gk) N x := by
  refine .andI ?_ ?_
  · unfold positiveTerms
    ipra_enter [hi] with [hs] using [subst_sourceReady]
    have near := hn.allOpen.wk.impE hi
    rw [split_weight_body_at]
    exact split_positive_row gd gk (var 0) _ hs near
  · unfold positiveTerms
    ipra_enter [hi] with [hv] using [subst_scalarAt]
    rw [argument_body_at]
    exact argument_positive_row gk (var 0) _ hv

/-! ### The anchored stage family -/

/-- The stage family of the anchored grid: kernels and arguments of the anchored quadrature. -/
abbrev anchoredStage (g : Grid) (r : PTm 1) : Grid := stageGrid (anchorGrid g r)

/-- The weight body of the anchored stage family: density and Jacobian of `stageGrid g`, kernel of
`anchoredStage g r`. -/
abbrev anchoredWeightBody (g : Grid) (r : PTm 1) : PTm 2 := splitWeightBody (stageGrid g) (anchoredStage g r)

/-- The argument body of the anchored stage family. -/
abbrev anchoredArgumentBody (g : Grid) (r : PTm 1) : PTm 2 := argumentBody (anchoredStage g r)

/-- **Positivity of the anchored stage quadrature** from the density inputs of the unanchored stage
family. -/
theorem anchored_positive_grid (g : Grid) (r : PTm 1) (N t x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g) N (pairT t x)) :
    Γ ⊢[PRAAx] positiveTerms (anchoredWeightBody g r) N (pairT t x) ⋏
      positiveTerms (anchoredArgumentBody g r) N (pairT t x) :=
  split_positive_grid _ _ N _ hs hn hs.andE₂.andE₂.andE₁

/-- The source of the base grid is ready if the source of its stage family is ready at one stage. -/
theorem base_ready_of_stage (g : Grid) (t x : PTm n) (h : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x)) :
    Γ ⊢[PRAAx] sourceReady g x := by
  have clock : Γ ⊢[PRAAx] scalarAt (stageGrid g).logClock (pairT t x) ≐ scalarAt g.logClock x := at_stage _ t x
  have mesh : Γ ⊢[PRAAx] GammaEulerConstantName.mesh (scalarAt (stageGrid g).logClock (pairT t x)) ≐
      GammaEulerConstantName.mesh (scalarAt g.logClock x) :=
    congrMul (.eqRefl _) (congrAp2 powF clock (.eqRefl two))
  exact .andI (le_congr (at_stage g.gridClock t x) clock h.andE₁)
    (.andI (le_congr (.eqRefl _) (at_stage g.source.modulus t x) h.andE₂.andE₁)
      (.andI (le_congr (.eqRefl _) (at_stage g.shiftDenominator t x) h.andE₂.andE₂.andE₁)
        ((at_stage g.source.mesh t x).eqSymm.eqTrans (h.andE₂.andE₂.andE₂.eqTrans mesh))))

#print axioms anchor_node_num
#print axioms anchor_offset_room
#print axioms anchor_source_ready
#print axioms split_positive_grid
#print axioms anchored_positive_grid
#print axioms base_ready_of_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainGrid
