import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnsplitNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeilingTest

/-! # One height test on the principal mesh

The discriminant, the norm and its valuation row select the price.
The index uses the actual number of copies. No height witness or
allocation between archimedean components is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FinalLevelPlaceCount (fullCount)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalCorrectedPrice (demandAt)
open TerminalGainCopies (copies)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalIndexCofinal (copiesAt)
open TerminalJoinNearBound (baseLogDen rankFraction)
open TerminalLocalHeight (Chart Budget)
open TerminalRateCeiling (top bottom under under_of_ceiling)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateSchedule (price)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B I Q r v : PTm 1) (a : Chart)

def principalChartCap :=
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let h := a.clearing
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r)
    (succ (denominatorOf Q))
  chartCap a (count z+succ (denominatorOf Q)) (denominator s x t B) c.mesh c.horizon
    (chartGeometry s t B I c.mesh c.horizon r v)

theorem upper_net_at_chart_cap (d T : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one d) (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hp : Γ ⊢[PRAAx] le one a.power)
    (copiesFit : Γ ⊢[PRAAx] le T (copiesAt s t B v d)) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    a.index = TerminalIndexTable.table z a.power T →
    (Γ ⊢[PRAAx] upperNet s t B I Q a.clearing r v (principalChartCap s t B I Q r v a)
      (combinedRow z a.clearing r a.combined)) := by
  intro z index
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let D := denominator s x t B
  let h := a.clearing
  let A := valuationClearing z h
  let N := count z+succ (denominatorOf Q)
  let J := factor s t*baseLogDen s x t B
  let R := copies (correction z A r (valuationRow z Q h r)) (J*h)
  let demand := demandAt z R (rank s t B (clearing z A*h*r)) one D N
  let c := price s x t B p I demand N
  let g := chartGeometry s t B I c.mesh c.horizon r v
  let b := chartQuote a N D c.mesh c.horizon g
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (TerminalRateSelected.selected s x t B I sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  have ok := (cofinal_margin s x t B p sources.andE₁ sources.andE₂ places hB).andE₁
  have long : Γ ⊢[PRAAx] le (count z) N := le_add_right _ _
  have inside : Γ ⊢[PRAAx] le z.far N := le_trans win.andE₁ (le_trans (le_succ_self _) long)
  have hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x) :=
    CenteredGeometricPrimeModelGuard.totient_positive _
      (SpreadWeightLogNear.far_cutoff_guards s x t sources.andE₁ sources.andE₂ places).andE₂.andE₁
  have hw : Γ ⊢[PRAAx] le one g.weight := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive _) (Common.one_le_two_mul _ hf)) (factorial_positive _)
  have idx := chart_index_at_price s t B I p demand N v d T a left right sources places hB
    (Common.one_le_mul _ _ hm hp) copiesFit index win long
  have rates := chart_rates a N c.mesh c.horizon s t B I r v d hw idx
  let W := (weighted (combinedRow z h r a.combined) (column c.mesh c.horizon)).sum N (var 0)
  let arch := chartCap a N D c.mesh c.horizon g
  refine scheduled_net s t B I demand N r v d A a.auxiliary (chartStackBudget a N D c.mesh c.horizon b)
    arch W left sources large div hB bounds hd rv fit rates ?_
  refine measured_of_chart a N D c.mesh c.horizon z r b arch ok inside hm hp ?_
  ipra_zle [Budget.arch,chartStackBudget,b,chartQuote,arch] 0

/-- An exact integer comparison sufficient for the logarithmic estimate.
The preceding numerator leaves one unit to cover the exponential ceiling. -/
def chartHeightTest :=
  let D := denominator s cutoffCoordinate t B
  let b := ZT.ofNat a.clearing*principalChartCap s t B I Q r v a - ZT.ofNat one
  le (zabs (numeratorOf Q)*bottom D b) (top D b*denominatorOf Q)

theorem under_of_chart_test
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (nz : Γ ⊢[PRAAx] nonzero Q)
    (test : Γ ⊢[PRAAx] chartHeightTest s t B I Q r v a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate t B)
      (ZT.ofNat a.clearing*principalChartCap s t B I Q r v a) :=
  under_of_ceiling _ _ _ _ (exact_scale s _ t B sources.andE₁ sources.andE₂ places hB).andE₁
    (.andI nz (denominator_positive Q)) test

#print axioms upper_net_at_chart_cap
#print axioms under_of_chart_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
