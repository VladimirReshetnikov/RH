import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockAgree

/-!
# The configuration tower respects provable equality of its input values

`PrimeRemainderPairedSourceConfiguration.originalSource C q` computes, from the eleven scalar
programs of a configuration `C : Inputs` and a modulus program `q`, the harmonic mesh, the factorial
horizon and the centre pair of an arithmetic source. This module shows that the VALUES of these four
programs at an input depend only on the values of ten programs of `C` at that input (the scale, the
exponent, the two moduli, the twist, the length, the external cutoff and the three minima
`coarseMin`, `logMin`, `harmonicMin`) and on the value of `q`.

The tower is first read in named stages (all equalities below hold by unfolding definitions):

* `stageOrder`, `stageCube`, `stagePower`: the order `K`, `a³`, and `Q^(K+1)` for the fine
  denominator `Q = fineDenominator C`;
* `stageRatio`, `stageCap`, `stagePrecision`: the scan ratio, the cutoff unit and the entry
  precision;
* `stageDenominator`, `stageHorizon`, `stageLast`: the coarse denominator of the common grid, the
  scan horizon and the last geometric cutoff;
* `stageLog C q`, `stageHarmonic C q`: the logarithm clock and the harmonic horizon of the source
  with modulus `q`;
* `stageObservation C q`: the centre observation.

`mesh_read`, `harmonic_read`, `center_pos_read`, `center_neg_read` express the mesh, the horizon and
the two centre parts of `originalSource C q` through these stages.

For two configurations `C`, `C'` and two inputs `y`, `y'` whose ten field values agree
(`FieldsAgree Γ y y' C C'`, a bundle of ten derivations `Γ ⊢ f(y) ≐ f'(y')`), and two modulus
programs with `Γ ⊢ q(y) ≐ q'(y')`:

* `mesh_agree`: the meshes of `originalSource C q` at `y` and of `originalSource C' q'` at `y'` are
  provably equal;
* `source_horizon_agree`: so are the factorial horizons;
* `center_neg_agree`, `center_pos_agree`: so are the two centre parts.

The proofs apply the congruences of `NearRowsBlockAgree` along the stages. No field of the tower
that enters the near power bound depends on the configuration beyond these values; in particular the
factorial horizon and the centre stage depend on a cutoff only through the scale.

Nothing is assumed: `FieldsAgree` is an explicit hypothesis of each congruence, and it is derived
for the block configuration in `NearRowsBlockGrid`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockTower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GammaEulerConstantName (mesh)
open GaussianCoefficientNameBounds (unit)
open NearRowsBlockAgree
open NearRowsBlockSubstStages (centerNegValue centerPosValue)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderChartCutoffGrowth (chartStage)
open PrimeRemainderPairFineClock (cutoffDemand pairFineDenominator)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderPairedSourceConfiguration
  (Inputs centerBound centerStage commonGrid eulerStage fineDenominator harmonicHorizon logMinimum
    originalSource scanDemand)
open PrimeRemainderRationalEntrySchedule (entryPrecision)
open PrimeRemainderSharedEulerClocks (laterHarmonicHorizon laterLogClock)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedCoarseFloor sharedRatio)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowFloorReadiness (floorLogStage)
open SignedGammaMomentBudget (order)
open SignedGammaWindowSelection.Grid (scalarAt)

/-! ### The stages of the tower -/

/-- The order `K` of the common grid. -/
def stageOrder (C : Inputs) : PTm 1 := order (succ C.exponent)

/-- The cube `a³` of the scale. -/
def stageCube (C : Inputs) : PTm 1 := pw C.geometry.scale (num 3)

/-- The chart denominator `Q^(K+1)`. -/
def stagePower (C : Inputs) : PTm 1 := pw (fineDenominator C) (succ (stageOrder C))

/-- The scan ratio. -/
def stageRatio (C : Inputs) : PTm 1 :=
  sharedRatio (stageCube C) (centerBound C) (stagePower C) (scanDemand C)

/-- The cutoff unit of the scan. -/
def stageCap (C : Inputs) : PTm 1 :=
  unit (PrimeRemainderZerothGridSchedule.cutoffExponent (stageCube C) (stageRatio C))

/-- The entry precision of the later stages. -/
def stagePrecision (C : Inputs) : PTm 1 :=
  entryPrecision (succ (chartPrimePrecision (stageCube C) (stagePower C))) (stageCap C)

/-- The coarse denominator of the common grid. -/
def stageDenominator (C : Inputs) : PTm 1 :=
  succ (sharedCoarseFloor (stageCube C) (fineDenominator C) (stageOrder C) (centerBound C)
    (scanDemand C)+C.coarseMin)

/-- The scan horizon. -/
def stageHorizon (C : Inputs) : PTm 1 := succ (stageDenominator C*stageRatio C)

/-- The last geometric cutoff of the scan. -/
def stageLast (C : Inputs) : PTm 1 :=
  quo (pw (pw (succ (stageDenominator C)) (stageCube C)) (pred (stageHorizon C)))
    (pw (pw (stageDenominator C) (stageCube C)) (pred (stageHorizon C)))

/-- The logarithm clock of the source with modulus `q`. -/
def stageLog (C : Inputs) (q : PTm 1) : PTm 1 :=
  laterLogClock q C.twist C.geometry.scale (fineDenominator C) (stageLast C) (eulerStage C q)
    (stagePrecision C) (logMinimum C)

/-- The harmonic horizon of the source with modulus `q`. -/
def stageHarmonic (C : Inputs) (q : PTm 1) : PTm 1 :=
  laterHarmonicHorizon (stageLog C q) (stageDenominator C) (stageCap C) (stagePower C) C.harmonicMin

/-- The centre observation of the source with modulus `q`. -/
def stageObservation (C : Inputs) (q : PTm 1) : PTm 1 :=
  center (centerStage C q) q C.twist C.length (table q C.twist)

/-! ### Reading the tower in stages -/

theorem fine_read (C : Inputs) :
    fineDenominator C = pairFineDenominator C.leftModulus C.rightModulus C.twist C.length
      C.geometry.scale (stageOrder C) C.externalCutoff
      (pairFineExtra C.leftModulus C.rightModulus C.twist C.length C.geometry.scale
        (stageOrder C)) := rfl

theorem bound_read (C : Inputs) :
    centerBound C = cap C.leftModulus C.twist C.length+cap C.rightModulus C.twist C.length := rfl

theorem demand_read (C : Inputs) :
    scanDemand C = cutoffDemand C.leftModulus C.rightModulus C.geometry.scale (fineDenominator C)
      (stageOrder C) C.externalCutoff := rfl

theorem euler_read (C : Inputs) (q : PTm 1) :
    eulerStage C q = chartStage q C.geometry.scale (fineDenominator C) (stageOrder C) := rfl

theorem center_stage_read (C : Inputs) (q : PTm 1) :
    centerStage C q = PrimeRemainderChosenMeshChart.centerClock q C.length C.geometry.scale
      (fineDenominator C) (stageOrder C) := rfl

theorem log_minimum_read (C : Inputs) :
    logMinimum C = C.logMin+floorLogStage (commonGrid C) (var 0) C.exponent := rfl

theorem grid_scale_read (C : Inputs) : (commonGrid C).scale = C.geometry.scale := rfl

theorem grid_denominator_read (C : Inputs) : (commonGrid C).denominator = stageDenominator C := rfl

/-- The mesh of the original source is the mesh of its logarithm clock. -/
theorem mesh_read (C : Inputs) (q : PTm 1) :
    (originalSource C q).arithmetic.mesh = mesh (stageLog C q) := rfl

/-- The common factorial horizon is twice the sum of the two harmonic horizons. -/
theorem harmonic_read (C : Inputs) :
    harmonicHorizon C = two*(stageHarmonic C C.leftModulus+stageHarmonic C C.rightModulus) := rfl

theorem source_horizon_read (C : Inputs) (q : PTm 1) :
    (originalSource C q).arithmetic.horizon = harmonicHorizon C := rfl

/-- The positive centre part is the rounding of the centre observation to the factorial of the
common horizon. -/
theorem center_pos_read (C : Inputs) (q : PTm 1) :
    (originalSource C q).centerPos =
      centerPosValue (stageObservation C q) (fact (harmonicHorizon C)) := rfl

theorem center_neg_read (C : Inputs) (q : PTm 1) :
    (originalSource C q).centerNeg =
      centerNegValue (stageObservation C q) (fact (harmonicHorizon C)) := rfl

/-! ### Agreement of the field values -/

variable {n : ℕ} {Γ : List (Fm PTm n)} {y y' : PTm n}

/-- The ten scalar programs of two configurations that enter the mesh, the horizon and the centres
have provably equal values at the two inputs. -/
structure FieldsAgree (Γ : List (Fm PTm n)) (y y' : PTm n) (C C' : Inputs) : Prop where
  scale : Agree Γ y y' C.geometry.scale C'.geometry.scale
  exponent : Agree Γ y y' C.exponent C'.exponent
  leftModulus : Agree Γ y y' C.leftModulus C'.leftModulus
  rightModulus : Agree Γ y y' C.rightModulus C'.rightModulus
  twist : Agree Γ y y' C.twist C'.twist
  length : Agree Γ y y' C.length C'.length
  externalCutoff : Agree Γ y y' C.externalCutoff C'.externalCutoff
  coarseMin : Agree Γ y y' C.coarseMin C'.coarseMin
  logMin : Agree Γ y y' C.logMin C'.logMin
  harmonicMin : Agree Γ y y' C.harmonicMin C'.harmonicMin

variable {C C' : Inputs}

theorem order_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageOrder C) (stageOrder C') := agree_order h.exponent

theorem cube_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageCube C) (stageCube C') := agree_cube h.scale

theorem fine_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (fineDenominator C) (fineDenominator C') := by
  rw [fine_read C, fine_read C']
  exact agree_pairFineDenominator h.leftModulus h.rightModulus h.twist h.length h.scale
    (order_agree h) h.externalCutoff
    (agree_pairFineExtra h.leftModulus h.rightModulus h.twist h.length h.scale (order_agree h))

theorem bound_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (centerBound C) (centerBound C') := by
  rw [bound_read C, bound_read C']
  exact agree_add (agree_cap h.leftModulus h.twist h.length)
    (agree_cap h.rightModulus h.twist h.length)

theorem demand_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (scanDemand C) (scanDemand C') := by
  rw [demand_read C, demand_read C']
  exact agree_cutoffDemand h.leftModulus h.rightModulus h.scale (fine_agree h) (order_agree h)
    h.externalCutoff

theorem power_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stagePower C) (stagePower C') :=
  agree_pw (fine_agree h) (agree_succ (order_agree h))

theorem ratio_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageRatio C) (stageRatio C') :=
  agree_sharedRatio (cube_agree h) (bound_agree h) (power_agree h) (demand_agree h)

theorem cap_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageCap C) (stageCap C') :=
  agree_unit (agree_gridCutoffExponent (cube_agree h) (ratio_agree h))

theorem precision_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stagePrecision C) (stagePrecision C') :=
  agree_entryPrecision (agree_succ (agree_chartPrimePrecision (cube_agree h) (power_agree h)))
    (cap_agree h)

theorem denominator_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageDenominator C) (stageDenominator C') :=
  agree_succ (agree_add (agree_sharedCoarseFloor (cube_agree h) (fine_agree h) (order_agree h)
    (bound_agree h) (demand_agree h)) h.coarseMin)

theorem horizon_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageHorizon C) (stageHorizon C') :=
  agree_succ (agree_mul (denominator_agree h) (ratio_agree h))

theorem last_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (stageLast C) (stageLast C') :=
  agree_quo
    (agree_pw (agree_pw (agree_succ (denominator_agree h)) (cube_agree h))
      (agree_pred (horizon_agree h)))
    (agree_pw (agree_pw (denominator_agree h) (cube_agree h)) (agree_pred (horizon_agree h)))

theorem euler_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1} (hq : Agree Γ y y' q q') :
    Agree Γ y y' (eulerStage C q) (eulerStage C' q') := by
  rw [euler_read C q, euler_read C' q']
  exact agree_chartStage hq h.scale (fine_agree h) (order_agree h)

theorem log_minimum_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (logMinimum C) (logMinimum C') := by
  rw [log_minimum_read C, log_minimum_read C']
  have scale : Agree Γ y y' (commonGrid C).scale (commonGrid C').scale := h.scale
  have denominator : Agree Γ y y' (commonGrid C).denominator (commonGrid C').denominator :=
    denominator_agree h
  exact agree_add h.logMin (agree_floorLogStage scale denominator h.exponent)

theorem log_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1} (hq : Agree Γ y y' q q') :
    Agree Γ y y' (stageLog C q) (stageLog C' q') :=
  agree_laterLogClock hq h.twist h.scale (fine_agree h) (last_agree h) (euler_agree h hq)
    (precision_agree h) (log_minimum_agree h)

theorem harmonic_stage_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1}
    (hq : Agree Γ y y' q q') : Agree Γ y y' (stageHarmonic C q) (stageHarmonic C' q') :=
  agree_laterHarmonicHorizon (log_agree h hq) (denominator_agree h) (cap_agree h) (power_agree h)
    h.harmonicMin

/-- **The mesh.** -/
theorem mesh_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1} (hq : Agree Γ y y' q q') :
    Agree Γ y y' (originalSource C q).arithmetic.mesh (originalSource C' q').arithmetic.mesh := by
  rw [mesh_read C q, mesh_read C' q']
  exact agree_mesh (log_agree h hq)

/-- The common factorial horizon. -/
theorem harmonic_agree (h : FieldsAgree Γ y y' C C') :
    Agree Γ y y' (harmonicHorizon C) (harmonicHorizon C') := by
  rw [harmonic_read C, harmonic_read C']
  exact agree_double (agree_add (harmonic_stage_agree h h.leftModulus)
    (harmonic_stage_agree h h.rightModulus))

/-- **The factorial horizon.** -/
theorem source_horizon_agree (h : FieldsAgree Γ y y' C C') (q q' : PTm 1) :
    Agree Γ y y' (originalSource C q).arithmetic.horizon
      (originalSource C' q').arithmetic.horizon := by
  rw [source_horizon_read C q, source_horizon_read C' q']
  exact harmonic_agree h

theorem center_stage_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1}
    (hq : Agree Γ y y' q q') : Agree Γ y y' (centerStage C q) (centerStage C' q') := by
  rw [center_stage_read C q, center_stage_read C' q']
  exact agree_centerClock hq h.length h.scale (fine_agree h) (order_agree h)

theorem observation_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1}
    (hq : Agree Γ y y' q q') : Agree Γ y y' (stageObservation C q) (stageObservation C' q') :=
  agree_center (center_stage_agree h hq) hq h.twist h.length (agree_table hq h.twist)

/-- **The positive centre part.** -/
theorem center_pos_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1} (hq : Agree Γ y y' q q') :
    Agree Γ y y' (originalSource C q).centerPos (originalSource C' q').centerPos := by
  rw [center_pos_read C q, center_pos_read C' q']
  exact agree_centerPosValue (observation_agree h hq) (agree_fact (harmonic_agree h))

/-- **The negative centre part.** -/
theorem center_neg_agree (h : FieldsAgree Γ y y' C C') {q q' : PTm 1} (hq : Agree Γ y y' q q') :
    Agree Γ y y' (originalSource C q).centerNeg (originalSource C' q').centerNeg := by
  rw [center_neg_read C q, center_neg_read C' q']
  exact agree_centerNegValue (observation_agree h hq) (agree_fact (harmonic_agree h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockTower
