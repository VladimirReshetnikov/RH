import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockGrid

/-!
# The node-source density: each node reads the source configured for its own cutoff

Notation of `PrimeRemainderDyadicLaplaceQuadrature`: a grid `g` at the datum `x` has the dyadic
denominator `b = 2^v`, the nodes `a_i = b + o + i`, the integer cutoffs `k_i = ⌊a_i/b⌋ + 1`, the near
order `j` and the barrier clock. Notation of `NearRowsCofinal`: for a configuration `S` and an
exponent program `t` of the packed input `z = (k, x)`, `movingSource S t` is the arithmetic source of
the cofinal near bound at the cutoff coordinate `fstT z` (twist, modulus, harmonic mesh and factorial
horizon of the configuration `atNear S (fstT z) t`, cutoff `fstT z`), with the centres `movingNeg`,
`movingPos`.

## What ties the density of a grid to one configuration

The density `density g i x` of the quadrature reads, besides the node geometry (`offset`,
`gridClock`, the node index) and the scalars `nearOrder`, `barrierClock`:

* the source `g.source` at the datum `x`: the modulus (through `φ(q)`), the cutoff field (through
  `cutoff!` in `fractionalDen`, `fractionalPos`, `fractionalNeg`), the factorial horizon (through
  `horizon!`), the twist and the mesh (through the arithmetic coefficient of `fractionalPos`);
* the two centres `g.centerNeg x`, `g.centerPos x`;
* the log clock `g.logClock x`, through the mesh factor `m = 4 · 2^(p ∸ v)` of the harmonic logarithm
  in `fractionalNeg`.

Positivity of one row (`positive_row`) reads `sourceReady g x` only through three facts at that row:
`v ≤ p`, `1 ≤ q(x)` and `mesh(x) = mesh p`, and the near row only at the node's own cutoff `k_i`.
None of these compares two nodes. So nothing forces the source to be the same at all nodes: the
density at node `i` may read a source and centres that are programs of the packed input
`(k_i, x)`.

## The definition

`nodeDensity g S t i x` is the density at node `i` of the moving source at `X_i = (k_i, x)`
(`nodeInput`): the source `movingSource S t` read at `X_i`, its centres at `X_i`, the log clock
`nodeLog S t` of the moving configuration at `X_i` (whose mesh is the moving mesh, by an identity of
programs), and the near order, barrier clock and node geometry of `g` at `x`. `nodeWeight gd gk S t`
multiplies it by the Jacobian `1/a_i` of `gd` and the kernel of `gk` (as `AnchoredChainGrid.splitWeight`).

## Results (arbitrary terms, arbitrary context)

* `log_floor`: the moving log clock is at least the log floor `S.logMin` of the configuration (the
  later log clock adds `logMin` as a summand);
* `node_mesh`: the moving mesh at `X_i` is the mesh of the moving log clock at `X_i`;
* `node_near`: the cofinal near bound of the moving source at `(k_i, x)` (`movingPower`) is the near
  bound that `PrimeRemainderPositiveLaplaceDensity.dyadic_density_from_near` reads, for the source
  `movingSource S t` at the datum `X_i`, when the exponent `t(X_i)` is `j + 1`;
* `node_density_positive`: **row-local positivity**: `nodeReady` at node `i` (the three per-node
  readiness facts `v ≤ p_i`, `1 ≤ q(X_i)`, `t(X_i) = j + 1`) and the cofinal near bound at
  `(k_i, x)` give a nonnegative canonical density at node `i`; no other node is read;
* `node_weight_positive`: the same for the node-source weight.

Not proved here: nothing beyond the displayed hypotheses. Which configurations and exponents make
`nodeReady` and the moving near bound hold at every node of a window is `NodeSourceWindow`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceDensity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply)
open GaussianRationalHorner (canonical qmul)
open PrimeRemainderDyadicCutoffBound (meshFactor rightCutoff)
open PrimeRemainderFractionalCenteredBound (fractionalDen fractionalPos fractionalNeg)
open PrimeRemainderPositiveLaplaceDensity (densityPoint dyadic_density_from_near)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff kernel)
open NearRowsCofinal (movingConfig movingSource movingNeg movingPos movingPower)
open NearRowsNodes (nearPower)
open NearRowsCongruence (near_power_congr)
open NearRowsBlockGrid (cutoff_coordinate_at)
open PrimeRemainderPairedSourceConfiguration (Inputs sourceStages logMinimum commonGrid)
open PrimeRemainderSharedEulerClocks (laterLogClock)
open PrimeRemainderWindowFloorReadiness (floorLogStage)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The definitions -/

/-- The log clock of the moving configuration, a program of the packed input `(k, x)`. Its mesh is
the harmonic mesh of `movingSource S t`. -/
def nodeLog (S : Inputs) (t : PTm 1) : PTm 1 := (sourceStages (movingConfig S t) S.leftModulus).log

/-- The packed input `(k_i, x)` of the node `i`. -/
def nodeInput (g : Grid) (i x : PTm n) : PTm n := pairT (integerCutoff g i x) x

/-- **The node-source density**: the density at node `i` of the source configured for the cutoff
`k_i` of that node, with its own centres and log clock, read at `(k_i, x)`. -/
def nodeDensity (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) : PTm n :=
  let a := nodeNum g i x
  let b := nodeDen g x
  let X := nodeInput g i x
  let j := scalarAt g.nearOrder x
  let w := succ (j+succ j)
  let m := meshFactor (scalarAt (nodeLog S t) X) (scalarAt g.gridClock x)
  let P := fractionalPos (movingSource S t) a b (integerCutoff g i x) X (scalarAt (movingNeg S t) X)
  let N := fractionalNeg (movingSource S t) a b m X (scalarAt (movingPos S t) X)
  let Q := fractionalDen (movingSource S t) a X
  densityPoint a b j w (unit (scalarAt g.barrierClock x)) P N Q

/-- **The node-source weight**: node-source density and Jacobian `1/a_i` of `gd`, kernel of `gk`. -/
def nodeWeight (gd gk : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) : PTm n :=
  qmul (nodeDensity gd S t i x) (qmul (radiusPoint one (nodeNum gd i x)) (kernel gk i x))

/-- The weight program `(i, x) ↦ nodeWeight gd gk S t i x`. -/
def nodeWeightBody (gd gk : Grid) (S : Inputs) (t : PTm 1) : PTm 2 := nodeWeight gd gk S t (var 0) (var 1)

/-- **Per-node readiness** (replaces `sourceReady` of a density grid): at `X_i = (k_i, x)`, the dyadic
clock is at most the moving log clock, the modulus is positive, and the exponent of the moving bound
is `j + 1`. -/
def nodeReady (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) : Fm PTm n :=
  le (scalarAt g.gridClock x) (scalarAt (nodeLog S t) (nodeInput g i x)) ⋏
  le one (scalarAt S.leftModulus (nodeInput g i x)) ⋏
  (scalarAt t (nodeInput g i x) ≐ succ (scalarAt g.nearOrder x))

/-! ### The moving log clock -/

/-- The later log clock is at least its floor summand. -/
theorem later_log_floor (q d a Q X u e pMin : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt pMin y) (scalarAt (laterLogClock q d a Q X u e pMin) y) := by
  simp only [laterLogClock, scalarAt, PTm.subst_add]
  exact le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_left _ _))

/-- **The moving log clock is at least the log floor of the configuration.** -/
theorem log_floor (S : Inputs) (t : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt S.logMin y) (scalarAt (nodeLog S t) y) := by
  have first : Γ ⊢[PRAAx] le (scalarAt S.logMin y) (scalarAt (logMinimum (movingConfig S t)) y) := by
    show Γ ⊢[PRAAx] le _ (scalarAt (S.logMin+floorLogStage (commonGrid (movingConfig S t)) (var 0)
      (movingConfig S t).exponent) y)
    simp only [scalarAt, PTm.subst_add]
    exact le_add_right _ _
  have second : Γ ⊢[PRAAx] le (scalarAt (logMinimum (movingConfig S t)) y) (scalarAt (nodeLog S t) y) := by
    show Γ ⊢[PRAAx] le _ (scalarAt (laterLogClock _ _ _ _ _ _ _ (logMinimum (movingConfig S t))) y)
    exact later_log_floor _ _ _ _ _ _ _ _ y
  exact le_trans first second

/-- **The moving mesh is the mesh of the moving log clock.** -/
theorem node_mesh (S : Inputs) (t : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] scalarAt (movingSource S t).mesh y ≐ GammaEulerConstantName.mesh (scalarAt (nodeLog S t) y) := by
  show Γ ⊢[PRAAx] scalarAt (GammaEulerConstantName.mesh (nodeLog S t)) y ≐
    GammaEulerConstantName.mesh (scalarAt (nodeLog S t) y)
  simp only [scalarAt, GammaEulerConstantName.subst_mesh]; exact .eqRefl _

/-! ### The near bound at a node -/

/-- **The moving near bound in the form the density reads.** The cofinal near bound of the moving
source at `(k, x)`, with exponent `t(k, x) = j + 1`, is the near bound of `atCutoff` of the moving
source at `(k, (k, x))`, the form of `dyadic_density_from_near` for the source `movingSource S t`
at the datum `(k, x)`. -/
theorem node_near (S : Inputs) (t : PTm 1) (k x j : PTm n)
    (ht : Γ ⊢[PRAAx] scalarAt t (pairT k x) ≐ succ j)
    (near : Γ ⊢[PRAAx] movingPower S t k x) :
    Γ ⊢[PRAAx] nearPower (atCutoff (movingSource S t)) k (succ j) (pairT k (pairT k x))
      (scalarAt (movingNeg S t) (pairT k x)) (scalarAt (movingPos S t) (pairT k x)) :=
  near_power_congr (movingSource S t) (atCutoff (movingSource S t)) k k (scalarAt t (pairT k x)) (succ j)
    (pairT k x) (pairT k (pairT k x)) _ _ _ _
    (at_cutoff_field (movingSource S t).twist k (pairT k x)).eqSymm
    (at_cutoff_field (movingSource S t).modulus k (pairT k x)).eqSymm
    ((cutoff_coordinate_at k x).eqTrans (at_cutoff_value (movingSource S t) k (pairT k x)).eqSymm)
    (at_cutoff_field (movingSource S t).mesh k (pairT k x)).eqSymm
    (at_cutoff_field (movingSource S t).horizon k (pairT k x)).eqSymm
    (.eqRefl k) ht (.eqRefl _) (.eqRefl _) near

/-! ### Row-local positivity -/

/-- **Row-local positivity of the node-source density.** Per-node readiness and the cofinal near
bound at the node's own packed input `(k_i, x)` give a nonnegative canonical density at node `i`. -/
theorem node_density_positive (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x)
    (near : Γ ⊢[PRAAx] movingPower S t (integerCutoff g i x) x) :
    Γ ⊢[PRAAx] positive (nodeDensity g S t i x) ⋏ canonical (nodeDensity g S t i x) := by
  let k := integerCutoff g i x
  let X := pairT k x
  let v := scalarAt g.gridClock x
  let j := scalarAt g.nearOrder x
  have ha : Γ ⊢[PRAAx] le (unit v) (nodeNum g i x) := le_add_right _ _
  have hK : Γ ⊢[PRAAx] le k (scalarAt (movingSource S t).cutoff X) :=
    le_congr (.eqRefl k) (cutoff_coordinate_at k x).eqSymm (le_refl k)
  have moved := node_near S t k x j ready.andE₂.andE₂ near
  have den := dyadic_density_from_near (movingSource S t) (nodeNum g i x) v (scalarAt (nodeLog S t) X) j X
    (scalarAt (movingNeg S t) X) (scalarAt (movingPos S t) X) (unit (scalarAt g.barrierClock x))
    ha ready.andE₁ ready.andE₂.andE₁ (unit_positive _) (node_mesh S t X) hK moved
  exact .andI den.andE₂.andE₁ den.andE₂.andE₂.andE₁

/-- **Row-local positivity of the node-source weight.** -/
theorem node_weight_positive (gd gk : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady gd S t i x)
    (near : Γ ⊢[PRAAx] movingPower S t (integerCutoff gd i x) x) :
    Γ ⊢[PRAAx] positive (nodeWeight gd gk S t i x) := by
  have hd := (node_density_positive gd S t i x ready near).andE₁
  have ha : Γ ⊢[PRAAx] le one (nodeNum gd i x) := le_trans (unit_positive _) (le_add_right _ _)
  have jac := actual_positive_fraction one (nodeNum gd i x) ha
  have exp : Γ ⊢[PRAAx] positive (kernel gk i x) :=
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive (scalarAt gk.kernelClock x)
      (nodeNum gk i x) (nodeDen gk x) (scalarAt gk.kernelNumerator x) (scalarAt gk.kernelDenominator x)
  exact positive_multiply _ _ hd (positive_multiply _ _ jac exp)

/-- The weight program at a node. -/
theorem node_weight_body_at (gd gk : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) :
    inst2 (nodeWeightBody gd gk S t) i x = nodeWeight gd gk S t i x := by
  simp [inst2,nodeWeightBody,nodeWeight,nodeDensity,nodeInput,kernel,nodeDen,nodeNum,integerCutoff,
    subst_scalarAt,subst_pairT,
    PrimeRemainderPositiveLaplaceDensity.densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,
    PrimeRemainderFractionalCenteredBound.fractionalPos,PrimeRemainderFractionalCenteredBound.fractionalNeg,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.meshFactor,PrimeRemainderDyadicCutoffBound.rightCutoff,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.data,PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

#print axioms log_floor
#print axioms node_mesh
#print axioms node_near
#print axioms node_density_positive
#print axioms node_weight_positive
#print axioms node_weight_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceDensity
