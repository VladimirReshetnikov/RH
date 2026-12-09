import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeDensityFixedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeDensityFixedLog
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-!
# The whole node density against one fixed source, within `5·2^{-ρ}`

Notation of `WindowBridgeNodeSource` and `NodeCentresDensity`: at node `i` of a grid `g` at the datum
`x` (node `a = a_i`, `b = 2^v`, cutoff `k = k_i`, packed input `X = (k, x)`), the node source
`σ_i = nodeSource g s₀` (mesh `M_i`, horizon factorial `F_i`, modulus `q(x)`), the node centre
`c_i/F_i`, the mesh factor `m_i = 4·2^{p_i ∸ v}` of the log clock `p_i` and `h = φ(q)`. By
`node_source_bridge` the window density at the node, with its Jacobian, is `Bar/(bD) − R_i` with the
**node remainder**

    R_i = P_i − (1/b)·c_i/F_i − fractionalLog(a, b, m_i, F_i)/(b·h·F_i)     (`nodeRemainder`),

`P_i = normalizedPrefix σ_i a b k X`. The fixed source `τ = fixedSource s₁ N` of a configuration `s₁`
read at `y` (`NodeDensityFixedSource`: mesh `M'`, horizon factorial `F'`, centre `c'/F'`, log clock
`p'`, mesh factor `m' = 4·2^{p' ∸ v}`) gives at the same point the **fixed remainder**

    R' = P' − (1/b)·c'/F' − fractionalLog(a, b, m', F')/(b·φ(q₁(y))·F')       (`fixedRemainder`),

`P' = normalizedPrefix τ a b k y`, and the fixed density `Bar/(bD) − R'` (`fixedShare`).

## Main results (arbitrary terms, arbitrary context)

* `node_remainder_fixed`: `|R_i − R'| ≤ 5·2^{-ρ}`;
* `node_density_fixed`: `|(Bar/(bD) − R_i) − (Bar/(bD) − R')| ≤ 5·2^{-ρ}`;
* `node_density_frozen`: the same for the concrete fixed source of `s₀` itself frozen at a cutoff
  program `n₀` (`frozenConfig s₀ n₀ t₀ = atNear s₀ n₀ t₀`, read at `y = x`), where every hypothesis on
  `s₁` becomes one on `s₀`.

The hypotheses, with `T = 8·(k + 1)·2^ρ`:

* free-field lower bounds on `s₀` at `x` and on `s₁` at `y` (for the frozen source only `s₀`):
  `v ≤ logMin`, `T ≤ 4·2^{logMin}`, `(k + 1)·T ≤ 2^{harmonicMin}`, `2^{2^ρ} ≤ externalCutoff`;
* the specification of the fixed source: `s₁` at `y` has the modulus, twist and length of `s₀` at
  `x` (`hq`, `hd`, `hJ`), its scale is `≥ 1` (`ha₁`), and its cutoff program covers the node,
  `k ≤ N(y)` (`cap`) — all automatic for the frozen source except `cap`;
* the source guard `srcF` (`q, d` a source at `x`), as in `NodeCentresClose`.

The error splits as `2^{-ρ}` (prime part, `NodeDensityFixedHorizon.node_prime_small`), `3·2^{-ρ}`
(centres, `NodeDensityFixedSource.fixed_centre_close`) and `2^{-ρ}` (log terms,
`NodeDensityFixedLog.log_small`, with `b·m_i = M_i`, `b·m' = M'` from `v ≤ logMin`).

Not proved here: nothing beyond the displayed hypotheses. The identification of `Bar/(bD) − R_i`
with the node density `ρ_i·(1/a_i)` itself is the node bridge (`node_source_bridge`, under per-node
readiness and the moving near bound); it is applied in `NodeDensityFixedBridge`. The free fields are
programs of the datum: a window needs the lower bounds at its last node (they grow with `k`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderCenterName (source)
open PrimeRemainderDyadicCutoffBound (meshFactor right_cutoff_bounds dyadic_mesh_factor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeLog nodeInput node_mesh log_floor)
open NodeCoefficientsNode (nodeSource node_mesh_floor node_prime_part_close)
open NodeCentresDensity (primeCentre nodeCentre primeError primeDen)
open NodeDensityFixedHorizon (node_horizon_pays node_prime_small)
open NodeDensityFixedLog (log_small)
open NodeDensityFixedSource (fixedSource fixedLog fixedCentre fixed_mesh fixed_mesh_floor fixed_log_floor
  fixed_horizon_pays fixed_centre_close frozenConfig frozen_scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The remainders -/

/-- The log term `L/(b·h·F)` of a remainder, `L = fractionalLog a b m F`, `h = φ(q)`. -/
def logTerm (a b m F h : PTm n) : PTm n := radiusPoint (fractionalLog a b m F) (b*h*F)

/-- The remainder `P − (1/b)·c − L/(b·h·F)` of a window density at the node `a/b`. -/
def remainder (P c a b m F h : PTm n) : PTm n := qsub (primeCentre P c b) (logTerm a b m F h)

/-- **The node remainder** `R_i` of the node-source density at node `i`. -/
abbrev nodeRemainder (g : Grid) (s₀ : Inputs) (i x : PTm n) : PTm n :=
  remainder
    (normalizedPrefix (nodeSource g s₀) (nodeNum g i x) (nodeDen g x) (integerCutoff g i x) (nodeInput g i x))
    (nodeCentre g s₀ i x) (nodeNum g i x) (nodeDen g x)
    (meshFactor (scalarAt (nodeLog (liftInputs s₀) (lift (blockOrder g))) (nodeInput g i x)) (scalarAt g.gridClock x))
    (fact (scalarAt (nodeSource g s₀).horizon (nodeInput g i x)))
    (phi (scalarAt (nodeSource g s₀).modulus (nodeInput g i x)))

/-- **The fixed remainder** `R'` of the fixed source of `s₁` (cutoff `N`, read at `y`) at node `i`. -/
abbrev fixedRemainder (g : Grid) (s₁ : Inputs) (N : PTm 1) (i x y : PTm n) : PTm n :=
  remainder
    (normalizedPrefix (fixedSource s₁ N) (nodeNum g i x) (nodeDen g x) (integerCutoff g i x) y)
    (fixedCentre s₁ y) (nodeNum g i x) (nodeDen g x)
    (meshFactor (scalarAt (fixedLog s₁) y) (scalarAt g.gridClock x))
    (fact (scalarAt (fixedSource s₁ N).horizon y))
    (phi (scalarAt (fixedSource s₁ N).modulus y))

/-- The barrier share `Bar/(b·D)` at node `i` (near order `j`, `w = 2j + 2`, `D = 2^u`). -/
abbrev barrierAt (g : Grid) (i x : PTm n) : PTm n :=
  radiusPoint
    (barrier (nodeNum g i x) (nodeDen g x) (scalarAt g.nearOrder x)
      (succ (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x))) (unit (scalarAt g.barrierClock x)))
    (nodeDen g x*unit (scalarAt g.barrierClock x))

/-! ### Small facts -/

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

/-- `V ≤ F` from `T ≤ M` and `M·(k + 1)·T ≤ F`, `T = 8·(k + 1)·V`. -/
private theorem unit_le_horizon (M F k V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le (num 8*(succ k*V)) M) (hF : Γ ⊢[PRAAx] le (M*(succ k*(num 8*(succ k*V)))) F) :
    Γ ⊢[PRAAx] le V F := by
  have hT : Γ ⊢[PRAAx] le one (succ k*(num 8*(succ k*V))) := by ipra_le! with [hV]
  have e : Γ ⊢[PRAAx] le (M*one) (M*(succ k*(num 8*(succ k*V)))) := mul_le_mul_left M hT
  ipra_le! with [hM, hF, e, hV]

/-! ### The remainder at a node against the fixed one -/

/-- **The node remainder against the fixed remainder**: `|R_i − R'| ≤ 5·2^{-ρ}`. -/
theorem node_remainder_fixed (g : Grid) (s₀ s₁ : Inputs) (N : PTm 1) (i x y ρ : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ scalarAt s₀.leftModulus x)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist y ≐ scalarAt s₀.twist x)
    (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ scalarAt s₀.length x)
    (ha₁ : Γ ⊢[PRAAx] le one (scalarAt s₁.geometry.scale y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt N y))
    (hv : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv₁ : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₁.logMin y))
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hT₁ : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₁.logMin y)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hH₁ : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₁.harmonicMin y)))
    (hExt : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₀.externalCutoff x))
    (hExt₁ : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₁.externalCutoff y)) :
    Γ ⊢[PRAAx] distanceBounded (nodeRemainder g s₀ i x) (fixedRemainder g s₁ N i x y) (num 5) (unit ρ) := by
  let S := liftInputs s₀
  let t := lift (blockOrder g)
  let τ := fixedSource s₁ N
  let k := integerCutoff g i x
  let a := nodeNum g i x
  let b := nodeDen g x
  let v := scalarAt g.gridClock x
  let X := nodeInput g i x
  let V := unit ρ
  let T := num 8*(succ k*V)
  let M := scalarAt (nodeSource g s₀).mesh X
  let M' := scalarAt τ.mesh y
  let p := scalarAt (nodeLog S t) X
  let p' := scalarAt (fixedLog s₁) y
  let H := scalarAt (nodeSource g s₀).horizon X
  let H' := scalarAt τ.horizon y
  let h := phi (scalarAt (nodeSource g s₀).modulus X)
  have hV : Γ ⊢[PRAAx] le one V := unit_positive ρ
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hab : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hak : Γ ⊢[PRAAx] le a (k*b) := (right_cutoff_bounds a b hb).andE₂.andE₁
  -- the node mesh and horizon
  have hM : Γ ⊢[PRAAx] le T M := le_trans hT (node_mesh_floor g s₀ i x)
  have hFM : Γ ⊢[PRAAx] le (M*(succ k*T)) (fact H) := le_trans (mul_le_mul_left M hH) (node_horizon_pays g s₀ i x)
  -- the fixed mesh and horizon
  have hM' : Γ ⊢[PRAAx] le T M' := le_trans hT₁ (fixed_mesh_floor s₁ N y)
  have hFM' : Γ ⊢[PRAAx] le (M'*(succ k*T)) (fact H') := le_trans (mul_le_mul_left M' hH₁) (fixed_horizon_pays s₁ N y)
  have hM1' : Γ ⊢[PRAAx] le one M' := le_trans (GammaEulerConstantName.mesh_positive _) (fixed_mesh_floor s₁ N y)
  -- the prime part
  have prime := node_prime_part_close g s₀ τ i x y hd hq hM1' cap
  have small := node_prime_small g s₀ τ i x y ρ hT hH hM' hFM'
  have prime' : Γ ⊢[PRAAx] distanceBounded (normalizedPrefix (nodeSource g s₀) a b k X)
      (normalizedPrefix τ a b k y) one V :=
    distance_radius_mono _ _ _ _ _ _ (prime_den_positive g s₀ τ i x y hM1') hV
      (le_congr (.eqRefl _) (one_mul _).eqSymm small) prime
  -- the centres
  have centre := fixed_centre_close g s₀ s₁ N i x y ρ ρ hq hd hJ ha₁ srcF hExt hExt₁ (le_refl ρ)
    (unit_le_horizon M (fact H) k V hV hM hFM) (unit_le_horizon M' (fact H') k V hV hM' hFM')
  have scaled := distance_mul_left_one hV (inverse_den_bounded b hb) centre
  have pc := difference_distance _ _ _ _ _ _ _ hV prime' scaled
  -- the log terms
  have hvp : Γ ⊢[PRAAx] le v p :=
    le_trans hv (le_congr (at_cutoff_field s₀.logMin k x) (.eqRefl _) (log_floor S t X))
  have hvp' : Γ ⊢[PRAAx] le v p' := le_trans hv₁ (fixed_log_floor s₁ y)
  have dm := dyadic_mesh_factor p v hvp
  have dm' := dyadic_mesh_factor p' v hvp'
  have eM : Γ ⊢[PRAAx] b*meshFactor p v ≐ M := dm.andE₂.eqSymm.eqTrans (node_mesh S t X).eqSymm
  have eM' : Γ ⊢[PRAAx] b*meshFactor p' v ≐ M' := dm'.andE₂.eqSymm.eqTrans (fixed_mesh s₁ N y).eqSymm
  have hqx : Γ ⊢[PRAAx] le one (scalarAt (nodeSource g s₀).modulus X) :=
    le_congr (.eqRefl _) (at_cutoff_field s₀.leftModulus k x).eqSymm srcF.andE₁
  have eq : Γ ⊢[PRAAx] scalarAt τ.modulus y ≐ scalarAt (nodeSource g s₀).modulus X :=
    hq.eqTrans (at_cutoff_field s₀.leftModulus k x).eqSymm
  have eh : Γ ⊢[PRAAx] phi (scalarAt τ.modulus y) ≐ h := congrAp2 (sumF totBody) eq eq
  have log := log_small a b (meshFactor p v) (meshFactor p' v) H H' h k V hb hab hak dm.andE₁ dm'.andE₁
    (totient_positive _ hqx) hV
    (le_congr (.eqRefl _) eM.eqSymm hM) (le_congr (.eqRefl _) eM'.eqSymm hM')
    (le_congr (congrMul eM.eqSymm (.eqRefl _)) (.eqRefl _) hFM)
    (le_congr (congrMul eM'.eqSymm (.eqRefl _)) (.eqRefl _) hFM')
  have log' : Γ ⊢[PRAAx] distanceBounded (radiusPoint (fractionalLog a b (meshFactor p v) (fact H)) (b*h*fact H))
      (radiusPoint (fractionalLog a b (meshFactor p' v) (fact H')) (b*phi (scalarAt τ.modulus y)*fact H')) one V :=
    distance_congr (.eqRefl _) (radius_congr (.eqRefl _) (congrMul (congrMul (.eqRefl b) eh.eqSymm) (.eqRefl _)))
      (.eqRefl _) (.eqRefl _) log
  have total := difference_distance _ _ _ _ _ _ _ hV pc log'
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) total

/-- **The node density against the fixed density**: `|(Bar/(bD) − R_i) − (Bar/(bD) − R')| ≤ 5·2^{-ρ}`. -/
theorem node_density_fixed (g : Grid) (s₀ s₁ : Inputs) (N : PTm 1) (i x y ρ : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ scalarAt s₀.leftModulus x)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist y ≐ scalarAt s₀.twist x)
    (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ scalarAt s₀.length x)
    (ha₁ : Γ ⊢[PRAAx] le one (scalarAt s₁.geometry.scale y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt N y))
    (hv : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv₁ : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₁.logMin y))
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hT₁ : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₁.logMin y)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hH₁ : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₁.harmonicMin y)))
    (hExt : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₀.externalCutoff x))
    (hExt₁ : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₁.externalCutoff y)) :
    Γ ⊢[PRAAx] distanceBounded (qsub (barrierAt g i x) (nodeRemainder g s₀ i x))
      (qsub (barrierAt g i x) (fixedRemainder g s₁ N i x y)) (num 5) (unit ρ) := by
  have hV : Γ ⊢[PRAAx] le one (unit ρ) := unit_positive ρ
  have r := node_remainder_fixed g s₀ s₁ N i x y ρ hq hd hJ ha₁ srcF cap hv hv₁ hT hT₁ hH hH₁ hExt hExt₁
  have bar := GaussianRationalPowerDifference.distance_refl_zero (barrierAt g i x) (unit ρ) hV
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hV bar r)

/-- **The node density against the frozen source of `s₀`**: the fixed source of
`frozenConfig s₀ n₀ t₀ = atNear s₀ n₀ t₀` read at the datum `x`; all hypotheses are on `s₀` at `x`. -/
theorem node_density_frozen (g : Grid) (s₀ : Inputs) (n₀ t₀ N : PTm 1) (i x ρ : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt N x))
    (hv : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hExt : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₀.externalCutoff x)) :
    Γ ⊢[PRAAx] distanceBounded (qsub (barrierAt g i x) (nodeRemainder g s₀ i x))
      (qsub (barrierAt g i x) (fixedRemainder g (frozenConfig s₀ n₀ t₀) N i x x)) (num 5) (unit ρ) :=
  node_density_fixed g s₀ (frozenConfig s₀ n₀ t₀) N i x x ρ (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (frozen_scale_positive s₀ n₀ t₀ x) srcF cap hv hv hT hT hH hH hExt hExt

#print axioms node_remainder_fixed
#print axioms node_density_fixed
#print axioms node_density_frozen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixed
