import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCeilingReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortSample

/-! # Explicit bounds for short and auxiliary columns

The sampled short ratio and the cyclic cap give the short column
price. The reciprocal ceiling at the negative auxiliary price gives
the other ratio. Both use only the query, so we can fix them before
choosing the determinant or the arithmetic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor)
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelCofinalPower (piPrecision)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalLongFormBudget (rankFactor)
open RationalLogarithmRate (under under_weaken under_ceiling_reciprocal bottom top)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantProduct (columnNumerator columnWeight)
open TerminalGainArchActualPrice (meshFloor)
open TerminalRateCyclicSourceCap (afterSource cyclicCap column_budget inputPrice)
open TerminalRateDiagramRows (under_short)
open TerminalRateJetCenter (precision)
open TerminalRateProjectedColumn (auxiliary)
open private short_floor from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFloorPrice

variable {Γ : List (Fm PTm 1)} (q : Request) (w : NormPair)

def shortCapNum : PTm 1 :=
  let cap := cyclicCap q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  zabs (numeratorOf cap)*shortNum q

def shortCapDen : PTm 1 :=
  let cap := cyclicCap q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  denominatorOf cap*shortDen q

theorem short_sample_rate
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let c := w.factors.price q
    Γ ⊢[PRAAx] under (shortNum q) (shortDen q) (columnWeight s c.horizon)
      (afterSource s t (w.factors.precision q) (fieldDiscriminant s) c.mesh c.horizon) := by
  intro s t c
  let x := cutoffCoordinate
  let j := precision x
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have inv := w.principal_bounds q hN guard
  have margins := w.volume_margins q guard he hv inv.andE₁
  have mesh := margins.andE₂.andE₂.andE₂.andE₁
  exact under_short s t (w.factors.precision q) (fieldDiscriminant s)
    c.mesh c.horizon (piPrecision s x) j (unit j) (shortNum q) (shortDen q)
    src.andE₁ src.andE₂ (modulus_six q)
    (le_trans (le_add_right _ _) guard.andE₂.andE₂) (Common.one_le_succ _) mesh
    inv.andE₂.andE₁ inv.andE₂.andE₂.andE₁ inv.andE₂.andE₂.andE₂.andE₂
    (le_refl _) (le_refl _) (le_refl _) (short_sample_ratio q hN guard)

theorem short_column_rate
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let c := w.factors.price q
    let D := (w.factors.scale q).K
    let W := columnWeight s c.horizon
    let N := columnNumerator s t (w.factors.precision q) (fieldDiscriminant s) c.mesh c.horizon
    Γ ⊢[PRAAx] under (shortCapNum q) (shortCapDen q) D
      (zfloor N W+ZT.ofNat (D*pw cutoffCoordinate (num 99))-ZT.ofNat one) := by
  intro s t c D W N
  let B := w.factors.precision q
  let I := fieldDiscriminant s
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have clock := w.principal_bounds q hN guard
  have hm : Γ ⊢[PRAAx] le one c.mesh := le_trans (by ipra_le! using [meshFloor]) clock.andE₁
  have budget := column_budget s t B I c.mesh c.horizon src.andE₁ src.andE₂ (modulus_six q)
    (le_trans (le_add_right _ _) guard.andE₂.andE₂) (Common.one_le_succ _) hm clock.andE₂.andE₂.andE₁
  have scales := w.gram_scales q guard
  have full := RationalLogarithmRate.product scales.andE₂ budget.andE₁ (short_sample_rate q w hN guard he hv)
  exact short_floor (shortCapNum q) (shortCapDen q) W D (D*pw cutoffCoordinate (num 99)) N
    (inputPrice s cutoffCoordinate t c.mesh c.horizon+afterSource s t B I c.mesh c.horizon)
    scales.andE₁ scales.andE₂ full budget.andE₂

def auxiliaryPrice :=
  let z := principalData q q.tailOrder one
  ZT.ofNat (rankFactor z.far z.base*z.base)

def auxiliaryNum := bottom one (-auxiliaryPrice q)
def auxiliaryDen := top one (-auxiliaryPrice q)

theorem auxiliary_sample_ratio : Γ ⊢[PRAAx] NormPair.auxiliaryRatio q (auxiliaryNum q) (auxiliaryDen q) :=
  under_weaken (le_refl one) (under_ceiling_reciprocal one (-auxiliaryPrice q) (le_refl one))
    (by change Γ ⊢[PRAAx] zle (-(-auxiliaryPrice q)) (auxiliaryPrice q)
        ipra_zle 0)

def frameNum (r v e : PTm 1) :=
  pw (shortCapNum q) (e*r) * pw (auxiliaryNum q) (e*monus v r)

def frameDen (r v e : PTm 1) :=
  pw (shortCapDen q) (e*r) * pw (auxiliaryDen q) (e*monus v r)

theorem frame_cap_rate
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension) :
    Γ ⊢[PRAAx] under (frameNum q w.rank w.dimension w.degree) (frameDen q w.rank w.dimension w.degree)
      (w.factors.scale q).K (w.framePrice q) := by
  have hd := (w.gram_scales q guard).andE₁
  have aux := w.auxiliary_of_ratio q _ _ guard (auxiliary_sample_ratio q)
  exact RationalLogarithmRate.product hd
    (RationalLogarithmRate.power (w.degree*w.rank) hd (short_column_rate q w hN guard he hv))
    (RationalLogarithmRate.power (w.degree*monus w.dimension w.rank) hd aux)

#print axioms short_sample_rate
#print axioms short_column_rate
#print axioms auxiliary_sample_ratio
#print axioms frame_cap_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
