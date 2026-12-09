import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCentresStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockGridRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformCenterCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-!
# The centre at every node against one fixed centre

A source with a stored centre (`PrimeRemainderCenterObservation.withCenterObservation data z`) reads
at an input `x` the centre observation `Z = z(x)`, a Gaussian rational, and stores the rounding of
`re Z` to the denominator `F = (horizon(x))!`: the centre sample `c/F = (c₊ − c₋)/F`
(`PrimeRemainderZerothCenteredReadback.centerSample`) satisfies `|c/F − re Z| ≤ 1/F`
(`PrimeRemainderZerothCenterComparison.stored_center_distance`). For the original sources, `Z` is
the centre observation `center s q d J` at the stage `s` of the source; by
`PrimeRemainderCenterCofinality.centers_at_precision`, two observations at stages
`s, t ≥ centerClock r q J` are within `2^{-r}`.

## Results (arbitrary terms, arbitrary context)

* `centre_close`: two stored centres whose observations read `center s q d J` and `center t q d J`
  with `s, t ≥ centerClock r q J` (same `q, d, J`, `q, d` a source) satisfy

      |c/F − c'/F'| ≤ 1/F + 2^{-r} + 1/F' = (2^r F' + F F' + F 2^r)/(F 2^r F');

* `centre_small`: if moreover `2^ρ ≤ F`, `ρ ≤ r`, `2^ρ ≤ F'`, then `|c/F − c'/F'| ≤ 3·2^{-ρ}`;
* `node_horizon_floor`: at every node the horizon factorial is at least the mesh of the log floor,
  `F_i ≥ 4·2^{logMin(s₀)(x)}` (the horizon pays `mesh(p_i)·(S + 1)`, `BlockGridRoom.source_horizon_floor`,
  and `mesh(p_i) ≥ mesh(logMin)`, `NodeCoefficientsNode.node_mesh_floor`);
* `node_centre_close`: **the node centre against a fixed centre**: at node `i` (`X_i = (k_i, x)`),
  the stored centre `c_i/F_i` of the node source and any stored centre `c'/F'` (of a source read at
  `y`) whose observation reads `center t q d J` with `t ≥ centerClock r q J`, where
  `q, d, J = leftModulus, twist, length` of `s₀` at the datum `x`, satisfy

      |c_i/F_i − c'/F'| ≤ 1/F_i + 2^{-r} + 1/F'

  as soon as `q, d` is a source and `2^{2^r} ≤ externalCutoff(s₀)(x)` (`NodeCentresStage`);
* `node_centre_small`: the same, `≤ 3·2^{-ρ}`, when moreover `ρ ≤ r`, `ρ ≤ logMin(s₀)(x)` (so that
  `1/F_i ≤ 2^{-ρ}` by `node_horizon_floor`) and `2^ρ ≤ F'`.

All three error terms are therefore paid by free fields: `2^{-r}` by `externalCutoff(s₀)`, `1/F_i`
by `logMin(s₀)`, and `1/F'` by the fixed source's own horizon.

Not proved here: the fixed side is kept abstract (any `data'`, `z'`, `y`, `t` with the read
hypothesis `hRead'` and the stage hypothesis `ht`); for a fixed source built from a configuration
`s₁` with the same `q, d, J`, `ht` is `NodeCentresStage.config_centre_stage` at the external cutoff
of `s₁`. The wide source of `WideRightConcrete` has centres `0` and is not such a source.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresClose

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaRealValues (projection projection_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff)
open PrimeRemainderCenterCofinality (centerClock centers_at_precision)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center withCenterObservation)
open PrimeRemainderCenterProgram (original_center_at subst_center subst_twist_table)
open PrimeRemainderPairedSourceConfiguration (Inputs centerStage configuredSource originalSource
  harmonic_horizons_paid)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open PrimeRemainderZerothCenterComparison (stored_center_distance)
open PrimeRemainderZerothCenteredReadback (centerSample)
open PrimeRemainderZerothProjection (projection_readback)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingConfig)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeInput node_mesh)
open NodeCoefficientsNode (nodeSource node_mesh_floor)
open BlockGridRoom (source_horizon_floor)
open NodeCentresStage (node_centre_stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Two stored centres -/

/-- **Two stored centres beyond the precision-`r` floor** are within `1/F + 2^{-r} + 1/F'`. -/
theorem centre_close (data data' : Data) (z z' : PTm 1) (x y q d J s t r : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d)
    (hs : Γ ⊢[PRAAx] le (centerClock r q J) s) (ht : Γ ⊢[PRAAx] le (centerClock r q J) t)
    (hRead : Γ ⊢[PRAAx] scalarAt z x ≐ center s q d J (table q d))
    (hRead' : Γ ⊢[PRAAx] scalarAt z' y ≐ center t q d J (table q d)) :
    let F := fact (scalarAt data.arithmetic.horizon x)
    let F' := fact (scalarAt data'.arithmetic.horizon y)
    let U := unit r
    Γ ⊢[PRAAx] distanceBounded (centerSample (withCenterObservation data z) x)
      (centerSample (withCenterObservation data' z') y) (U*F'+F*F'+F*U) (F*U*F') := by
  intro F F' U
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hF' : Γ ⊢[PRAAx] le one F' := GammaEulerMesh.factorial_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have proj : Γ ⊢[PRAAx] projection (scalarAt z x) ≐ projection (center s q d J (table q d)) := by
    ipra_congr (projection (var 0) : PTm 1) with [hRead]
  have proj' : Γ ⊢[PRAAx] projection (scalarAt z' y) ≐ projection (center t q d J (table q d)) := by
    ipra_congr (projection (var 0) : PTm 1) with [hRead']
  have mid := distance_congr proj.eqSymm proj'.eqSymm (.eqRefl _) (.eqRefl _)
    (projection_distance _ _ one U hU (centers_at_precision r q d J s t hSrc.andE₁ hSrc.andE₂.andE₁
      hSrc.andE₂.andE₂.andE₁ hSrc.andE₂.andE₂.andE₂ hs ht))
  have left := distance_congr (.eqRefl _) (projection_readback _).eqSymm (.eqRefl _) (.eqRefl _)
    (stored_center_distance (Γ := Γ) data z x)
  have right := distance_symmetric _ _ _ _ hF' (distance_congr (.eqRefl _) (projection_readback _).eqSymm
    (.eqRefl _) (.eqRefl _) (stored_center_distance data' z' y))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle _ _ _ _ (F*U) one F' (by ipra_pos [hF, hU]) hF'
      (distance_triangle _ _ _ one F one U hF hU left mid) right)

/-- **The same, small**: `≤ 3·2^{-ρ}` when `2^ρ ≤ F`, `ρ ≤ r` and `2^ρ ≤ F'`. -/
theorem centre_small (z w F F' ρ r : PTm n) (hF : Γ ⊢[PRAAx] le (unit ρ) F)
    (hr : Γ ⊢[PRAAx] le ρ r) (hF' : Γ ⊢[PRAAx] le (unit ρ) F')
    (h : Γ ⊢[PRAAx] distanceBounded z w (unit r*F'+F*F'+F*unit r) (F*unit r*F')) :
    Γ ⊢[PRAAx] distanceBounded z w (num 3) (unit ρ) := by
  refine distance_radius_mono _ _ _ _ _ _ ?_ (unit_positive ρ) ?_ h
  · ipra_pos [le_trans (unit_positive ρ) hF, unit_positive r, le_trans (unit_positive ρ) hF']
  · ipra_le! with [hF, unit_monotone hr, hF']

/-! ### The horizon floor at the nodes -/

private theorem le_fact (H : PTm n) : Γ ⊢[PRAAx] le H (fact H) := by
  ipra_cases (zero_or_succ H) as [h0, hs]
  · exact le_congr h0.eqSymm (.eqRefl _) (zero_le _)
  · let p := pred H
    have e := (congrAp2 factF hs (.eqRefl zero)).eqTrans (fact_succ p zero)
    ipra_le! with [hs, e, GammaEulerMesh.factorial_positive p]

/-- **The horizon floor at every node**: `F_i ≥ mesh(logMin(s₀)(x)) = 4·2^{logMin(x)}`. -/
theorem node_horizon_floor (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt s₀.logMin x))
      (fact (scalarAt (nodeSource g s₀).horizon (nodeInput g i x))) :=
  let S := liftInputs s₀; let t := lift (blockOrder g); let c := movingConfig S t; let X := nodeInput g i x
  le_trans (le_congr (.eqRefl _) (node_mesh S t X) (node_mesh_floor g s₀ i x))
    (le_trans (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (Common.one_le_succ _)))
      (le_trans (source_horizon_floor c S.leftModulus X) (harmonic_horizons_paid c X).andE₁)) (le_fact _))

/-! ### The node centre -/

/-- **The node centre against a fixed centre**: `|c_i/F_i − c'/F'| ≤ 1/F_i + 2^{-r} + 1/F'`. -/
theorem node_centre_close (g : Grid) (s₀ : Inputs) (i x r : PTm n) (data' : Data) (z' : PTm 1)
    (y t : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x))
    (ht : Γ ⊢[PRAAx] le (centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x)) t)
    (hRead' : Γ ⊢[PRAAx] scalarAt z' y ≐ center t (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)
      (scalarAt s₀.length x) (table (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))) :
    let X := nodeInput g i x
    let F := fact (scalarAt (nodeSource g s₀).horizon X)
    let F' := fact (scalarAt data'.arithmetic.horizon y)
    let U := unit r
    Γ ⊢[PRAAx] distanceBounded
      (centerSample (originalSource (movingConfig (liftInputs s₀) (lift (blockOrder g))) (liftInputs s₀).leftModulus) X)
      (centerSample (withCenterObservation data' z') y) (U*F'+F*F'+F*U) (F*U*F') := by
  intro X F F' U
  let S := liftInputs s₀; let c := movingConfig S (lift (blockOrder g)); let data := configuredSource c S.leftModulus
  let k := integerCutoff g i x; let sX := scalarAt (centerStage c S.leftModulus) X
  let q := scalarAt s₀.leftModulus x; let d := scalarAt s₀.twist x; let J := scalarAt s₀.length x
  have hRead : Γ ⊢[PRAAx] scalarAt (center (centerStage c S.leftModulus) data.arithmetic.modulus
      data.arithmetic.twist c.length (table data.arithmetic.modulus data.arithmetic.twist)) X ≐
      center sX q d J (table q d) := by
    rw [original_center_at]
    show Γ ⊢[PRAAx] center sX (scalarAt (scalarAt s₀.leftModulus (sndT (var 0))) (pairT k x))
        (scalarAt (scalarAt s₀.twist (sndT (var 0))) (pairT k x))
        (scalarAt (scalarAt s₀.length (sndT (var 0))) (pairT k x))
        (table (scalarAt (scalarAt s₀.leftModulus (sndT (var 0))) (pairT k x))
          (scalarAt (scalarAt s₀.twist (sndT (var 0))) (pairT k x))) ≐ center sX q d J (table q d)
    ipra_congr (center (var 0) (var 1) (var 2) (var 3) (table (var 1) (var 2)) : PTm 4)
      with [(Prf.eqRefl sX : Γ ⊢[PRAAx] sX ≐ sX), at_cutoff_field s₀.leftModulus k x,
        at_cutoff_field s₀.twist k x, at_cutoff_field s₀.length k x]
      using [subst_center, subst_twist_table]
  exact centre_close data data' _ z' X y q d J sX t r srcF
    (node_centre_stage s₀ (lift (blockOrder g)) k x r hExt) ht hRead hRead'

/-- **The node centre, small**: `≤ 3·2^{-ρ}` when `ρ ≤ r`, `ρ ≤ logMin(s₀)(x)`, `2^ρ ≤ F'`. -/
theorem node_centre_small (g : Grid) (s₀ : Inputs) (i x r ρ : PTm n) (data' : Data) (z' : PTm 1)
    (y t : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x))
    (ht : Γ ⊢[PRAAx] le (centerClock r (scalarAt s₀.leftModulus x) (scalarAt s₀.length x)) t)
    (hRead' : Γ ⊢[PRAAx] scalarAt z' y ≐ center t (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)
      (scalarAt s₀.length x) (table (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)))
    (hρr : Γ ⊢[PRAAx] le ρ r) (hρL : Γ ⊢[PRAAx] le ρ (scalarAt s₀.logMin x))
    (hF' : Γ ⊢[PRAAx] le (unit ρ) (fact (scalarAt data'.arithmetic.horizon y))) :
    Γ ⊢[PRAAx] distanceBounded
      (centerSample (originalSource (movingConfig (liftInputs s₀) (lift (blockOrder g))) (liftInputs s₀).leftModulus)
        (nodeInput g i x))
      (centerSample (withCenterObservation data' z') y) (num 3) (unit ρ) :=
  centre_small _ _ _ _ ρ r
    (le_trans (unit_monotone hρL) (le_trans
      (by ipra_le! using [GammaEulerConstantName.mesh, GammaEulerConstantName.unit, unit] :
        Γ ⊢[PRAAx] le (unit (scalarAt s₀.logMin x)) (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
      (node_horizon_floor g s₀ i x)))
    hρr hF' (node_centre_close g s₀ i x r data' z' y t srcF hExt ht hRead')

#print axioms centre_close
#print axioms centre_small
#print axioms node_horizon_floor
#print axioms node_centre_close
#print axioms node_centre_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresClose
