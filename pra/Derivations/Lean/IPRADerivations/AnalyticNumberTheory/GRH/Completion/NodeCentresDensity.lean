import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCentresClose

/-!
# The prime part and the centre of the node density against one fixed source

Notation of `NodeCoefficientsNode` and `NodeCentresClose`: a grid `g` at the datum `x` (dyadic
denominator `b = 2^v`, node `a_i`, cutoff `k_i`), a configuration `s₀`, the node source
`σ_i = nodeSource g s₀` read at `X_i = (k_i, x)`, with prime prefix `P_i = normalizedPrefix σ_i a_i b k_i X_i`
and stored centre `c_i/F_i` (the centre sample of the original source of the moving configuration
at `X_i`). By `WindowBridgeNodeSource.node_source_bridge` the window density at node `i` is, up to the
barrier `Bar/(bD)`, minus the remainder

    P_i − (c₊ − c₋)/(b F_i) − fractionalLog/(b φ(q) F_i),

and the first two terms are the **prime-and-centre part** `primeCentre P_i (c_i/F_i) b = P_i − (1/b)·c_i/F_i`.
A fixed source `τ` read at `Y` (prefix `P = normalizedPrefix τ a_i b k_i Y`) together with a fixed
stored centre `c'/F'` gives the fixed part `primeCentre P (c'/F') b`.

## Results (arbitrary terms, arbitrary context)

* `node_density_close`: under the hypotheses of `NodeCoefficientsNode.node_prime_part_close`
  (`hd, hq, hM', cap`) and of `NodeCentresClose.node_centre_close` (`srcF, hExt, ht, hRead'`),

      |primeCentre P_i (c_i/F_i) b − primeCentre P (c'/F') b| ≤ W_i/B_i + (1/F_i + 2^{-r} + 1/F'),

  with `W_i/B_i` the prime error of `node_prime_part_close` (`primeError`, `primeDen`);
* `node_density_small`: if moreover the prime error is at most `2^{-ρ}` (`primeSmall`:
  `W_i·2^ρ ≤ B_i`), `ρ ≤ r`, `ρ ≤ logMin(s₀)(x)` and `2^ρ ≤ F'`, then the total error is
  `≤ 4·2^{-ρ} = 2^{-(ρ-2)}`.

Not proved here (explicit hypotheses):
* `primeSmall`: the smallness of the prime error. `node_prime_part_close` bounds it by
  `(2/b)·h(y_i)·(1/M_i + 1/M' + (k_i + 1)(M_i/F_i + M'/F'))`; the mesh terms are paid by `logMin` and
  the fixed mesh, but no lower bound `F_i ≥ M_i·(k_i + 1)·2^ρ` on the node horizon factorial is proved
  (only `F_i ≥ M_i`, `NodeCentresClose.node_horizon_floor`), and none for the fixed source;
* the hypotheses of `node_prime_part_close` on the fixed source (`hd`, `hq`, `hM'`, `cap`) and the
  fixed centre's read and stage (`hRead'`, `ht`) and horizon (`hF'`);
* the logarithm term `fractionalLog a_i b m_i F_i/(b φ(q) F_i)` of the remainder, which also depends on
  the node (through `m_i` and `F_i`), is not compared here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresDensity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center withCenterObservation)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderZerothCenteredReadback (centerSample)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingConfig)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeInput)
open NodeCoefficientsPrefix (errorScale hingeMass)
open NodeCoefficientsNode (nodeSource node_mesh_floor node_prime_part_close)
open NodeCentresClose (node_centre_close node_centre_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The prime-and-centre part** `P − (1/b)·c` of the remainder at a node. -/
def primeCentre (P c b : PTm n) : PTm n := qsub P (qmul (radiusPoint one b) c)

/-- The node's stored centre sample `c_i/F_i`. -/
abbrev nodeCentre (g : Grid) (s₀ : Inputs) (i x : PTm n) : PTm n :=
  centerSample (originalSource (movingConfig (liftInputs s₀) (lift (blockOrder g))) (liftInputs s₀).leftModulus)
    (nodeInput g i x)

/-- The numerator `W_i` of the prime error of `node_prime_part_close`. -/
abbrev primeError (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y : PTm n) : PTm n :=
  errorScale (nodeSource g s₀) τ (nodeInput g i x) Y (integerCutoff g i x) *
    hingeMass (nodeNum g i x) (nodeDen g x) (integerCutoff g i x) (fact (integerCutoff g i x))

/-- The denominator `B_i` of the prime error of `node_prime_part_close`. -/
abbrev primeDen (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y : PTm n) : PTm n :=
  scalarAt (nodeSource g s₀).mesh (nodeInput g i x) * scalarAt τ.mesh Y * fact (integerCutoff g i x) *
    fact (scalarAt (nodeSource g s₀).horizon (nodeInput g i x)) * fact (scalarAt τ.cutoff Y) *
    fact (scalarAt τ.horizon Y) * nodeNum g i x * nodeDen g x

private theorem prime_den_positive (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y : PTm n)
    (hM' : Γ ⊢[PRAAx] le one (scalarAt τ.mesh Y)) :
    Γ ⊢[PRAAx] le one (primeDen g s₀ τ i x Y) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive (scalarAt g.gridClock x)
  have ha : Γ ⊢[PRAAx] le one (nodeNum g i x) := le_trans hb (le_add_right _ _)
  have hM : Γ ⊢[PRAAx] le one (scalarAt (nodeSource g s₀).mesh (nodeInput g i x)) :=
    le_trans (GammaEulerConstantName.mesh_positive _) (node_mesh_floor g s₀ i x)
  have f (H : PTm n) : Γ ⊢[PRAAx] le one (fact H) := GammaEulerMesh.factorial_positive H
  exact positive_product _ _ (positive_product _ _ (positive_product _ _ (positive_product _ _
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hM hM') (f _)) (f _)) (f _)) (f _)) ha) hb

private theorem inverse_den_bounded (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (radiusPoint one b) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hb (le_refl one) (mul_le_mul_left one hb)
    (radius_bounded one b hb)

/-- **The prime-and-centre part at a node against the fixed one**:
`≤ W_i/B_i + (1/F_i + 2^{-r} + 1/F')`. -/
theorem node_density_close (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y r : PTm n)
    (data' : Data) (z' : PTm 1) (y t : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt τ.twist Y ≐ scalarAt s₀.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt τ.modulus Y ≐ scalarAt s₀.leftModulus x)
    (hM' : Γ ⊢[PRAAx] le one (scalarAt τ.mesh Y))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt τ.cutoff Y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x))
    (ht : Γ ⊢[PRAAx] le (centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x)) t)
    (hRead' : Γ ⊢[PRAAx] scalarAt z' y ≐ center t (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)
      (scalarAt s₀.length x) (table (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))) :
    let X := nodeInput g i x
    let k := integerCutoff g i x
    let a := nodeNum g i x
    let b := nodeDen g x
    let W := primeError g s₀ τ i x Y
    let B := primeDen g s₀ τ i x Y
    let F := fact (scalarAt (nodeSource g s₀).horizon X)
    let F' := fact (scalarAt data'.arithmetic.horizon y)
    let U := unit r
    let Nc := U*F'+F*F'+F*U
    let Dc := F*U*F'
    Γ ⊢[PRAAx] distanceBounded
      (primeCentre (normalizedPrefix (nodeSource g s₀) a b k X) (nodeCentre g s₀ i x) b)
      (primeCentre (normalizedPrefix τ a b k Y) (centerSample (withCenterObservation data' z') y) b)
      (W*Dc+one*Nc*B) (B*Dc) := by
  intro X k a b W B F F' U Nc Dc
  have hb : Γ ⊢[PRAAx] le one b := unit_positive (scalarAt g.gridClock x)
  have hB : Γ ⊢[PRAAx] le one B := prime_den_positive g s₀ τ i x Y hM'
  have hDc : Γ ⊢[PRAAx] le one Dc :=
    positive_product _ _ (positive_product _ _ (GammaEulerMesh.factorial_positive _) (unit_positive r))
      (GammaEulerMesh.factorial_positive _)
  have prime : Γ ⊢[PRAAx] distanceBounded (normalizedPrefix (nodeSource g s₀) a b k X)
      (normalizedPrefix τ a b k Y) W B := node_prime_part_close g s₀ τ i x Y hd hq hM' cap
  have centre : Γ ⊢[PRAAx] distanceBounded (nodeCentre g s₀ i x)
      (centerSample (withCenterObservation data' z') y) Nc Dc :=
    node_centre_close g s₀ i x r data' z' y t srcF hExt ht hRead'
  have scaled := distance_mul_left_one hDc (inverse_den_bounded b hb) centre
  have p2 := distance_radius_scale hB hDc prime
  have c2 := distance_radius_scale hDc hB scaled
  have c3 := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm Dc B) c2
  exact difference_distance _ _ _ _ _ _ _ (positive_product _ _ hB hDc) p2 c3

/-- **The prime-and-centre part at a node, small**: `≤ 4·2^{-ρ}` when the prime error is at most
`2^{-ρ}`, `ρ ≤ r`, `ρ ≤ logMin(s₀)(x)` and `2^ρ ≤ F'`. -/
theorem node_density_small (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y r ρ : PTm n)
    (data' : Data) (z' : PTm 1) (y t : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt τ.twist Y ≐ scalarAt s₀.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt τ.modulus Y ≐ scalarAt s₀.leftModulus x)
    (hM' : Γ ⊢[PRAAx] le one (scalarAt τ.mesh Y))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt τ.cutoff Y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x))
    (ht : Γ ⊢[PRAAx] le (centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x)) t)
    (hRead' : Γ ⊢[PRAAx] scalarAt z' y ≐ center t (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)
      (scalarAt s₀.length x) (table (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)))
    (primeSmall : Γ ⊢[PRAAx] le (primeError g s₀ τ i x Y*unit ρ) (primeDen g s₀ τ i x Y))
    (hρr : Γ ⊢[PRAAx] le ρ r) (hρL : Γ ⊢[PRAAx] le ρ (scalarAt s₀.logMin x))
    (hF' : Γ ⊢[PRAAx] le (unit ρ) (fact (scalarAt data'.arithmetic.horizon y))) :
    let X := nodeInput g i x
    let k := integerCutoff g i x
    let a := nodeNum g i x
    let b := nodeDen g x
    Γ ⊢[PRAAx] distanceBounded
      (primeCentre (normalizedPrefix (nodeSource g s₀) a b k X) (nodeCentre g s₀ i x) b)
      (primeCentre (normalizedPrefix τ a b k Y) (centerSample (withCenterObservation data' z') y) b)
      (num 4) (unit ρ) := by
  intro X k a b
  let V := unit ρ
  have hV : Γ ⊢[PRAAx] le one V := unit_positive ρ
  have hb : Γ ⊢[PRAAx] le one b := unit_positive (scalarAt g.gridClock x)
  have hB : Γ ⊢[PRAAx] le one (primeDen g s₀ τ i x Y) := prime_den_positive g s₀ τ i x Y hM'
  have prime : Γ ⊢[PRAAx] distanceBounded (normalizedPrefix (nodeSource g s₀) a b k X)
      (normalizedPrefix τ a b k Y) (primeError g s₀ τ i x Y) (primeDen g s₀ τ i x Y) :=
    node_prime_part_close g s₀ τ i x Y hd hq hM' cap
  have prime' : Γ ⊢[PRAAx] distanceBounded (normalizedPrefix (nodeSource g s₀) a b k X)
      (normalizedPrefix τ a b k Y) one V :=
    distance_radius_mono _ _ _ _ _ _ hB hV (le_congr (.eqRefl _) (one_mul _).eqSymm primeSmall) prime
  have centre : Γ ⊢[PRAAx] distanceBounded (nodeCentre g s₀ i x)
      (centerSample (withCenterObservation data' z') y) (num 3) V :=
    node_centre_small g s₀ i x r ρ data' z' y t srcF hExt ht hRead' hρr hρL hF'
  have scaled := distance_mul_left_one hV (inverse_den_bounded b hb) centre
  have total := difference_distance _ _ _ _ _ _ _ hV prime' scaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) total

#print axioms node_density_close
#print axioms node_density_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresDensity
