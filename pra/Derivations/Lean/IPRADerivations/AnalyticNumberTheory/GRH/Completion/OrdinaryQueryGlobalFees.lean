import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryExactVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMultiplierRows

/-! # A determinant criterion with the volume row fixed

For each prime compute the volume fee from the signed threshold
and the prescribed gamma row. This discharges both local gain
conditions. The logarithm and the two global fee bounds still
refer to the same rational product and the same rank data. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (threshold_on threshold_off chartFees chartLogBound
  columnArch columnLimit principalPrice valuationClearing valuationRow)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (multiplierInput exactVolume exact_volume_gain)
open TerminalIndexStack (powerBasis)
open TerminalJoinNearBound (rankFraction)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)

def exactVolumeTests (q : Request) (m P τ d r U : PTm 1) (a : TerminalCorrectedGram.Data 1) (G : ZB)
    (g v : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let V := exactVolume z (succ P) τ d r a G g v U
  let f := multiplierInput z (succ P) τ d a G V g v (powerBasis a.degree)
  let b := f.chart r
  let h := b.clearing
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let k := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let C := columnLimit s t B I c.mesh c.horizon
  let A := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r k ∈ Ω ∧ rankFraction s cutoffCoordinate t r k ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le (τ*d) (copiesAt s t B k d) ∈ Ω ∧
    nonzero U ∈ Ω ∧ nonzero g ∈ Ω ∧ nonzero v ∈ Ω ∧
    chartLogBound U (succ P) a.degree (a.auxiliary r) (denominator s cutoffCoordinate t B) A ∈ Ω ∧
    chartFees s t B I k N c.mesh c.horizon b (ZT.ofNat zero) (ZT.ofNat zero) ∈ Ω

theorem multiplier_of_exact_volume {M : PRAModel} {x : M.V} (q : Request) (m P τ d r U : PTm 1)
    (a : TerminalCorrectedGram.Data 1) (G : ZB) (g v : PTm 1)
    (h : exactVolumeTests q m P τ d r U a G g v (theory M x)) :
    let z := principalData q q.tailOrder (succ m)
    multiplierTests q m P τ d r U a G (exactVolume z (succ P) τ d r a G g v U) g v
      (theory M x) := by
  intro z
  obtain ⟨hd,hr,rv,fit,he,copies,hn,hg,hv,log,fees⟩ := h
  refine ⟨hd,hr,rv,fit,he,copies,hn,hg,hv,log,fees,?_⟩
  intro p _ _
  constructor
  · intro on
    ipra_derive [on]
    exact exact_volume_gain z (succ P) τ d r a G g v U p _ (threshold_on z p on)
  · intro off _
    ipra_derive [off]
    exact exact_volume_gain z (succ P) τ d r a G g v U p _ (threshold_off z p off)

theorem rh_of_exact_volume_at_cutoff
    (h : let q := (ordinary cutoff).actual cutoff cutoff
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           ∃ m P τ d r U a G g v, exactVolumeTests q m P τ d r U a G g v (theory M x)) :
    RHDerivable := by
  apply rh_of_multipliers_at_cutoff
  intro M x gen dom
  obtain ⟨m,P,τ,d,r,U,a,G,g,v,test⟩ := h M x gen dom
  let q := (ordinary cutoff).actual cutoff cutoff
  exact ⟨m,P,τ,d,r,U,a,G,_,g,v,multiplier_of_exact_volume q m P τ d r U a G g v test⟩

#print axioms multiplier_of_exact_volume
#print axioms rh_of_exact_volume_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
