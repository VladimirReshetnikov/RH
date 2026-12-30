import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFullIndex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeOptimalSplit

/-! # Six arithmetic parameters for the ordinary query

Take all available copies at width one and spend the greatest attainable
gamma amount. The remaining prime inequality is a signed sum of a
specified row. Both choices preserve feasibility in each generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (chartLogBound
  columnArch columnLimit principalPrice valuationClearing valuationRow)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (feeLimits jointCharge)
open SignedPrimeHeight (allocation total fitsTotal fits_of_split split_of_fits fits_smaller)
open TerminalJoinNearBound (rankFraction)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

def sixTests (q : Request) (m P r U e k : PTm 1)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := e*succ P
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let C := columnLimit s t B I c.mesh c.horizon
  let D := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  let F := feeLimits s t B I k N c.mesh c.horizon h
  let τ := copiesAt s t B k one
  let R := jointCharge z (succ P) τ one r e Q
  le one r ∈ Ω ∧ le r k ∈ Ω ∧ rankFraction s cutoffCoordinate t r k ∈ Ω ∧
    le one e ∈ Ω ∧ nonzero U ∈ Ω ∧
    chartLogBound U (succ P) e (monus k r) (denominator s cutoffCoordinate t B) D ∈ Ω ∧
    fitsTotal F.scale (monus k r) (total F.scale R) F.gamma F.volume ∈ Ω

theorem six_iff_joint (gen : Generated M x) (q : Request) (m P r U e k : PTm 1) :
    sixTests q m P r U e k (theory M x) ↔
      ∃ τ d A, jointTests q m P τ d r U e k A (theory M x) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := e*succ P
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let F := feeLimits s t B I k N c.mesh c.horizon h
  let τ' := copiesAt s t B k one
  let R' := jointCharge z (succ P) τ' one r e Q
  constructor
  · rintro ⟨hr,rv,fit,he,hn,log,paid⟩
    refine ⟨τ',one,allocation F.scale F.gamma,?_,hr,rv,fit,he,?_,hn,log,?_⟩
    · ipra_derive []
      exact le_refl _
    · ipra_derive []
      exact le_congr (Common.mul_one_right' τ') (.eqRefl _) (le_refl τ')
    · ipra_derive [paid]
      exact split_of_fits F.scale (monus k r) (total F.scale R') F.gamma F.volume paid
  · rintro ⟨τ,d,A,hd,hr,rv,fit,he,copies,hn,log,paid⟩
    have hz : le one z.baseLogDen ∈ theory M x := by
      ipra_derive []
      exact GammaEulerMesh.factorial_positive _
    have more : le (τ*d) (τ'*one) ∈ theory M x := by
      ipra_derive [hd,copies]
      have inc := width_one_maximum s t B k d hd
      exact le_trans copies (le_congr (.eqRefl _) (Common.mul_one_right' τ') inc)
    have small := reduce_joint_total (S := F.scale) (j := c.mesh) (l := c.horizon)
      gen rfl z (succ P) τ d τ' one r e Q hz more
    refine ⟨hr,rv,fit,he,hn,log,?_⟩
    ipra_derive [small,paid]
    have full := fits_of_split F.scale (monus k r)
      (total F.scale (jointCharge z (succ P) τ d r e Q)) F.gamma F.volume A paid
    exact fits_smaller F.scale (monus k r) _ F.gamma F.volume small full

#print axioms six_iff_joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
