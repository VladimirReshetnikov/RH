import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicLowerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicLogComparison

/-! # Testing both prime charges with a single lower logarithm

Sample the logarithm before choosing the rational factors. The same
sample determines the number of translates in the index allowance and
the loss used to choose the threshold. The later mesh computed from
the factors can use both bounds without rounding again. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleMultiple (weightBaseHorizon weight_base_window)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor)
open RationalLogarithmRate (lowerMeshNum lowerMeshDen lowerMeshDen_positive lower_mesh_le)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (withLog thresholdRow steps_at_lower_log index_at_lower_log
  threshold_at_lower_log)
open TerminalIndexTable (row)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (M d l p : PTm 1)

def sampledValue :=
  let z := principalData q q.tailOrder one
  let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
  let U := stepCount w.dimension one y.baseLogNum y.baseLogDen
  w.localAt q d l p (row y w.factors.power (U*one) p (var 0)) ((thresholdRow y).val p (var 0))

theorem value_of_sampled (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hm : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] w.sampledValue q M d l p) :
    Γ ⊢[PRAAx] w.localValue q d l p := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let B := w.factors.precision q
  let z := principalData q q.tailOrder B
  let a := lowerMeshNum z.base M
  let D := lowerMeshDen z.base M
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have range := fixed_conductor s x t src.andE₁ src.andE₂ large
  have win := weight_base_window z.conductor z.far range.andE₁
    (le_trans range.andE₁ range.andE₂) range.andE₂
  have hb := le_trans (pw_one_le Common.one_le_two _) win.andE₂.andE₁
  have later : Γ ⊢[PRAAx] le (B*succ z.base) (weightBaseHorizon B z.far) :=
    le_trans (mul_le_mul_left B win.andE₂.andE₂) (le_succ_self _)
  have mesh : Γ ⊢[PRAAx] le (num 72) B := Common.succ_le_succ (le_add_right _ _)
  have hd := lowerMeshDen_positive (Γ := Γ) z.base M
  have hD := factorial_positive (Γ := Γ) (weightBaseHorizon B z.far)
  have fit := lower_mesh_le z.base M B _ hb hm mesh later
  have count := steps_at_lower_log z a D w.dimension hd hD fit
  exact w.localAt_mono q d l p
    (index_at_lower_log z a D w.factors.power _ _ p hd hD fit count)
    (threshold_at_lower_log z a D p (pw_one_le Common.one_le_two _) hd hD fit) h

#print axioms value_of_sampled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
