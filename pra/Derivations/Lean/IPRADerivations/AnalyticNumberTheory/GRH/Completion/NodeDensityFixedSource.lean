import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeDensityFixedHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram

/-!
# A concrete fixed source with nonzero centres, built from one configuration

For a configuration `s₁ : Inputs` and a cutoff program `N`, the **fixed source** is the arithmetic
source of the left original source of `s₁` with the cutoff `N`,

    fixedSource s₁ N = { (originalSource s₁ q₁).arithmetic with cutoff := N },   q₁ = leftModulus(s₁),

(the shape of `PrimeRemainderPairedNearBound.nearSource`), its log clock is
`fixedLog s₁ = (sourceStages s₁ q₁).log` (mesh `M' = 4·2^{p'}`), and its stored centre is
`fixedCentre s₁ y = centerSample (originalSource s₁ q₁) y = c'/F'`, the rounding to `F' = H'!` of the
centre observation `center t q₁ d₁ J₁` at the centre stage `t = centerStage s₁ q₁ (y)` of `s₁`. These
centres are those of the configuration (not the zero centres of `WideRightConcrete.wideSource`).

## Results (arbitrary terms, arbitrary context)

* `fixed_mesh`, `fixed_mesh_floor`: `M' = mesh(p')` and `mesh(logMin(s₁)(y)) ≤ M'`;
* `fixed_log_floor`: `logMin(s₁)(y) ≤ p'`;
* `fixed_horizon_pays`: `M'·2^{harmonicMin(s₁)(y)} ≤ F'` (`NodeDensityFixedHorizon.config_horizon_floor`);
* `fixed_centre_stage`: if `1 ≤ scale(s₁)(y)` and `2^{2^r} ≤ externalCutoff(s₁)(y)`, the centre stage
  of `s₁` is beyond `centerClock r q J` whenever `q₁(y) = q`, `J₁(y) = J`
  (`NodeCentresStage.config_centre_stage`);
* `fixed_read`: the centre observation of `s₁` at `y` reads `center t q d J (table q d)` when
  `q₁(y) = q`, `d₁(y) = d`, `J₁(y) = J`;
* `fixed_centre_close`: **the node centre against the fixed centre**: if `s₁` at `y` has the
  modulus, twist and length of `s₀` at `x`, `q, d` is a source, `2^{2^r}` is below the external
  cutoffs of `s₀` at `x` and of `s₁` at `y`, `ρ ≤ r`, and `2^ρ ≤ F_i`, `2^ρ ≤ F'`, then
  `|c_i/F_i − c'/F'| ≤ 3·2^{-ρ}`;
* `frozenConfig`, `frozen_scale_positive`: the configuration `atNear s₀ n₀ t₀` of `s₀` frozen at one
  cutoff program `n₀` (the block configuration of `NearRowsBlockGrid`): its modulus, twist, length
  and free fields are those of `s₀`, and its scale is a power of two.

Not proved here: nothing beyond the displayed hypotheses; the source guard `q, d` of `s₀` at `x` is
a hypothesis (as in `NodeCentresClose`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (original_center_at subst_center subst_twist_table)
open PrimeRemainderPairedSourceConfiguration (Inputs centerStage configuredSource originalSource sourceStages)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderZerothCenteredReadback (centerSample)
open SignedGammaWindowSelection.Grid (scalarAt)
open NodeSourceDensity (nodeInput)
open NodeCoefficientsNode (nodeSource)
open NodeCentresStage (config_centre_stage)
open NodeCentresClose (node_centre_close centre_small)
open NodeCentresDensity (nodeCentre)
open NodeDensityFixedHorizon (config_log_floor config_horizon_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The fixed source -/

/-- **The fixed source** of the configuration `s₁` with the cutoff program `N`. -/
def fixedSource (s₁ : Inputs) (N : PTm 1) : SmoothingData :=
  { (originalSource s₁ s₁.leftModulus).arithmetic with cutoff := N }

/-- The log clock of the fixed source. -/
def fixedLog (s₁ : Inputs) : PTm 1 := (sourceStages s₁ s₁.leftModulus).log

/-- The stored centre `c'/F'` of the fixed source at `y`. -/
abbrev fixedCentre (s₁ : Inputs) (y : PTm n) : PTm n :=
  centerSample (originalSource s₁ s₁.leftModulus) y

/-- The centre observation program of `s₁` (its stored centre is the rounding of it). -/
abbrev fixedObservation (s₁ : Inputs) : PTm 1 :=
  center (centerStage s₁ s₁.leftModulus) (configuredSource s₁ s₁.leftModulus).arithmetic.modulus
    (configuredSource s₁ s₁.leftModulus).arithmetic.twist s₁.length
    (table (configuredSource s₁ s₁.leftModulus).arithmetic.modulus
      (configuredSource s₁ s₁.leftModulus).arithmetic.twist)

/-- The fixed mesh is the mesh of the fixed log clock. -/
theorem fixed_mesh (s₁ : Inputs) (N : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] scalarAt (fixedSource s₁ N).mesh y ≐ GammaEulerConstantName.mesh (scalarAt (fixedLog s₁) y) := by
  show Γ ⊢[PRAAx] scalarAt (GammaEulerConstantName.mesh (fixedLog s₁)) y ≐
    GammaEulerConstantName.mesh (scalarAt (fixedLog s₁) y)
  simp only [scalarAt, GammaEulerConstantName.subst_mesh]; exact .eqRefl _

/-- The fixed log clock is at least the free log floor of `s₁`. -/
theorem fixed_log_floor (s₁ : Inputs) (y : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt s₁.logMin y) (scalarAt (fixedLog s₁) y) :=
  config_log_floor s₁ y

/-- The fixed mesh is at least the mesh of the free log floor of `s₁`. -/
theorem fixed_mesh_floor (s₁ : Inputs) (N : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt s₁.logMin y)) (scalarAt (fixedSource s₁ N).mesh y) :=
  le_congr (.eqRefl _) (fixed_mesh s₁ N y).eqSymm
    (mul_le_mul_left (num 4) (unit_monotone (fixed_log_floor s₁ y)))

/-- **The fixed horizon factorial pays the fixed mesh times `2^{harmonicMin(s₁)(y)}`.** -/
theorem fixed_horizon_pays (s₁ : Inputs) (N : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (fixedSource s₁ N).mesh y*unit (scalarAt s₁.harmonicMin y))
      (fact (scalarAt (fixedSource s₁ N).horizon y)) :=
  le_congr (congrMul (fixed_mesh s₁ N y).eqSymm (.eqRefl _)) (.eqRefl _) (config_horizon_floor s₁ y)

/-! ### The fixed centre -/

/-- **The centre stage of `s₁` pays the precision `r`** at the modulus and length of the nodes. -/
theorem fixed_centre_stage (s₁ : Inputs) (y r q J : PTm n)
    (ha₁ : Γ ⊢[PRAAx] le one (scalarAt s₁.geometry.scale y))
    (hExt₁ : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₁.externalCutoff y))
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ q) (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ J) :
    Γ ⊢[PRAAx] le (centerClock r q J) (scalarAt (centerStage s₁ s₁.leftModulus) y) := by
  have stage := config_centre_stage s₁ s₁.leftModulus y r ha₁ hExt₁
  have eq : Γ ⊢[PRAAx] centerClock r (scalarAt s₁.leftModulus y) (scalarAt s₁.length y) ≐ centerClock r q J := by
    ipra_congr (centerClock (var 0) (var 1) (var 2) : PTm 3)
      with [(Prf.eqRefl r : Γ ⊢[PRAAx] r ≐ r), hq, hJ]
      using [NodeCentresStage.subst_centerClock]
  exact le_congr eq (.eqRefl _) stage

/-- **The centre observation of `s₁` at `y`** reads the centre at the modulus, twist and length of
the nodes. -/
theorem fixed_read (s₁ : Inputs) (y q d J : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ q) (hd : Γ ⊢[PRAAx] scalarAt s₁.twist y ≐ d)
    (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ J) :
    Γ ⊢[PRAAx] scalarAt (fixedObservation s₁) y ≐
      center (scalarAt (centerStage s₁ s₁.leftModulus) y) q d J (table q d) := by
  let t := scalarAt (centerStage s₁ s₁.leftModulus) y
  have hRead0 : Γ ⊢[PRAAx] center t (scalarAt s₁.leftModulus y) (scalarAt s₁.twist y) (scalarAt s₁.length y)
      (table (scalarAt s₁.leftModulus y) (scalarAt s₁.twist y)) ≐ center t q d J (table q d) := by
    ipra_congr (center (var 0) (var 1) (var 2) (var 3) (table (var 1) (var 2)) : PTm 4)
      with [(Prf.eqRefl t : Γ ⊢[PRAAx] t ≐ t), hq, hd, hJ]
      using [subst_center, subst_twist_table]
  rw [original_center_at]
  exact hRead0

/-- **The node centre against the fixed centre**: `|c_i/F_i − c'/F'| ≤ 3·2^{-ρ}`. -/
theorem fixed_centre_close (g : Grid) (s₀ s₁ : Inputs) (N : PTm 1) (i x y r ρ : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ scalarAt s₀.leftModulus x)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist y ≐ scalarAt s₀.twist x)
    (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ scalarAt s₀.length x)
    (ha₁ : Γ ⊢[PRAAx] le one (scalarAt s₁.geometry.scale y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hExt : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₀.externalCutoff x))
    (hExt₁ : Γ ⊢[PRAAx] le (unit (unit r)) (scalarAt s₁.externalCutoff y))
    (hρr : Γ ⊢[PRAAx] le ρ r)
    (hF : Γ ⊢[PRAAx] le (unit ρ) (fact (scalarAt (nodeSource g s₀).horizon (nodeInput g i x))))
    (hF' : Γ ⊢[PRAAx] le (unit ρ) (fact (scalarAt (fixedSource s₁ N).horizon y))) :
    Γ ⊢[PRAAx] distanceBounded (nodeCentre g s₀ i x) (fixedCentre s₁ y) (num 3) (unit ρ) := by
  have ht := fixed_centre_stage s₁ y r _ _ ha₁ hExt₁ hq hJ
  have hRead' := fixed_read s₁ y _ _ _ hq hd hJ
  exact centre_small _ _ _ _ ρ r hF hρr hF'
    (node_centre_close g s₀ i x r (configuredSource s₁ s₁.leftModulus) (fixedObservation s₁) y _
      srcF hExt ht hRead')

/-! ### The configuration of `s₀` frozen at one cutoff -/

/-- The configuration `s₀` frozen at the cutoff program `n₀` and the exponent program `t₀`. -/
abbrev frozenConfig (s₀ : Inputs) (n₀ t₀ : PTm 1) : Inputs :=
  PrimeRemainderCofinalNearScale.atNear s₀ n₀ t₀

/-- The scale of the frozen configuration is a power of two. -/
theorem frozen_scale_positive (s₀ : Inputs) (n₀ t₀ : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (frozenConfig s₀ n₀ t₀).geometry.scale x) := by
  show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderAdmissibleScale.chosenNearScale n₀
    (PrimeRemainderCofinalNearScale.nearExponent t₀)) x)
  simp only [PrimeRemainderAdmissibleScale.chosenNearScale, scalarAt, pw, subst_ap2, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact pw_one_le Common.one_le_two _

#print axioms fixed_mesh_floor
#print axioms fixed_horizon_pays
#print axioms fixed_centre_stage
#print axioms fixed_read
#print axioms fixed_centre_close
#print axioms frozen_scale_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedSource
