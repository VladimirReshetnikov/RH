import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourClockSubst
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourFixedMellinPoint

/-! A single grid for `2 ≤ Re s ≤ 3`, `|Im s| ≤ 1`. Its cutoff and
minimum grid clock are fixed before the optional reserve. The reserve
refines both the panels and the observations without changing the
Mellin cutoff or the required Taylor order. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open DecayScheduleHarmonic (gridLevel)
open DecayScheduleSmall (decayPrecisionLevel quadratureCost)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (SmoothingData)
open RHContourFixedMellinPoint (commonRadius)
open RHContourShortCutoff (bits)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision)
open WideRightSchedule (widePrecisionLevel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (q b m : PTm n) := pw (unit (bits q b m)) one

def minimumClock (q b m : PTm n) :=
  gridLevel (unit (bits q b m)) (cutoff q b m) (bits q b m)
    (quadratureCost (commonRadius b) (b*b) (cutoff q b m))

def gridClock (q b m extra : PTm n) := minimumClock q b m+extra

def principalClock (b m : PTm n) := binaryLength (b*b*(b*b))+succ m

def precision (q d b m extra : PTm n) :=
  widePrecisionLevel (num 3) q d b (unit (bits q b m)) one (succ m) (principalClock b m)
    (minimumClock q b m) + num 3*gridClock q b m extra + extra

def logClock (q d b m extra : PTm n) := headPrecision (precision q d b m extra) b

def mesh (q d b m extra : PTm n) := GammaEulerConstantName.mesh (logClock q d b m extra)

def source (q d b m extra : PTm 1) : SmoothingData where
  twist := d
  modulus := q
  cutoff := cutoff q b m
  mesh := mesh q d b m extra
  horizon := mesh q d b m extra*pw two (two*(two*cutoff q b m))

def grid (q d b m extra : PTm 1) : Grid where
  source := source q d b m extra
  offset := zero
  gridClock := gridClock q b m extra
  logClock := logClock q d b m extra
  nearOrder := zero
  centerNeg := zero
  centerPos := zero
  barrierClock := zero
  kernelClock := zero
  kernelNumerator := zero
  kernelDenominator := one
  shiftNumerator := zero
  shiftDenominator := one

ipra_subst cutoff
ipra_subst principalClock

ipra_subst minimumClock [gridLevel,quadratureCost,commonRadius,DecayGridPoint.pointRadius,
  PrimeRemainderMellinActivePrimitive.primitiveCost,PrimeRemainderMellinCutoffKernel.cost,
  PrimeRemainderMellinPowerSum.cost,PrimeRemainderMellinPowerCell.clockCost]
ipra_subst gridClock
ipra_subst precision [widePrecisionLevel,WideRightCost.twistBridgeCapW,decayPrecisionLevel,
  TwistScheduleSmall.twistPrecisionLevel,TwistScheduleSmall.twistTailLevel,
  TwistScheduleErrors.twistBridgeCap,TwistScheduleErrors.columnBits,TwistScheduleErrors.signedConst,
  MellinTwistQuadrature.twistTailError]
ipra_subst logClock
ipra_subst mesh [GammaEulerConstantName.mesh]

theorem clock_paid (q d b m extra : PTm n) :
    Γ ⊢[PRAAx] le (gridClock q b m extra+extra) (logClock q d b m extra) := by
  refine le_trans ?_ (MellinCostSchedule.head_precision_later _ _)
  ipra_le! using [precision]

/-- Increasing the optional reserve pays for a finer grid and leaves
at least twice as many digits as the grid clock after subtraction. -/
theorem reserve (q d b m extra : PTm n) :
    Γ ⊢[PRAAx] le extra (gridClock q b m extra) ⋏ le (num 3*gridClock q b m extra) (logClock q d b m extra) :=
  .andI (le_add_left _ _) (le_trans (le_trans (le_add_left _ _) (le_add_right _ _))
    (MellinCostSchedule.head_precision_later _ _))

theorem read (qF dF bF mF extraF : PTm 1) (x : PTm n) :
    let g := grid qF dF bF mF extraF
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let m := scalarAt mF x
    let extra := scalarAt extraF x
    let p := logClock q d b m extra
    let E := unit (bits q b m)
    Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero ⋏
      scalarAt g.gridClock x ≐ gridClock q b m extra ⋏ scalarAt g.logClock x ≐ p ⋏
      scalarAt g.source.cutoff x ≐ E ⋏ scalarAt g.source.mesh x ≐ num 4*unit p ⋏
      scalarAt g.source.horizon x ≐ num 4*unit p*pw two (two*(two*E)) := by
  intro g q d b m extra p E
  simp only [g,grid,source,scalarAt,subst_gridClock,subst_logClock,subst_cutoff,subst_mesh,
    PTm.subst_zero,PTm.subst_mul,PTm.subst_succ,two,one,pw,subst_ap2]
  refine .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _)
    (.andI (Common.pw_one E) (.andI (.eqRefl _) ?_))))
  exact congrMul (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (Common.pw_one E))) (.eqRefl _))

#print axioms clock_paid
#print axioms reserve
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortGrid
