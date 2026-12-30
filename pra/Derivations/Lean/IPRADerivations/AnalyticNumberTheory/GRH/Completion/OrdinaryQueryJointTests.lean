import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFeeLimits

/-! # Eliminate the two scalar multipliers and the field entries

Only the degree and the ambient column count of the corrected field
occur in the test. The prescribed gamma contribution can be any
signed row, and both scalar multipliers can be one. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero nonzero_one)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (chartLogBound
  columnArch columnLimit principalPrice valuationClearing valuationRow)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (feeLimits jointCharge feeRow split_fees_iff unit_fee_total)
open SignedPrimeHeight (split_of_eq)
open TerminalIndexStack (powerBasis)
open TerminalJoinNearBound (rankFraction)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

def jointTests (q : Request) (m P τ d r U e k : PTm 1) (A : ZB)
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
  let R := jointCharge z (succ P) τ d r e Q
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r k ∈ Ω ∧ rankFraction s cutoffCoordinate t r k ∈ Ω ∧
    le one e ∈ Ω ∧ le (τ*d) (copiesAt s t B k d) ∈ Ω ∧
    nonzero U ∈ Ω ∧
    chartLogBound U (succ P) e (monus k r) (denominator s cutoffCoordinate t B) D ∈ Ω ∧
    F.split (monus k r) R A ∈ Ω

theorem joint_of_exact (gen : Generated M x) (q : Request) (m P τ d r U : PTm 1)
    (a : TerminalCorrectedGram.Data 1) (G : ZB) (g v : PTm 1)
    (test : exactVolumeTests q m P τ d r U a G g v (theory M x)) :
    jointTests q m P τ d r U a.degree a.columnCount (feeRow a.degree (succ P) G g) (theory M x) := by
  obtain ⟨hd,hr,rv,fit,he,copies,hn,_,_,log,fees⟩ := test
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  exact ⟨hd,hr,rv,fit,he,copies,hn,log,
    (split_fees_iff gen s t B I a.columnCount N c.mesh c.horizon z (succ P) τ d r
      a G g v U (powerBasis a.degree) he).mp fees⟩

def dimensions (e k : PTm 1) : TerminalCorrectedGram.Data 1 :=
  ⟨zero,e,zero,zero,zero,k,zero,zero,zero⟩

theorem exact_of_joint (gen : Generated M x) (q : Request) (m P τ d r U e k : PTm 1) (G : ZB)
    (test : jointTests q m P τ d r U e k G (theory M x)) :
    exactVolumeTests q m P τ d r U (dimensions e k) G scalarOne scalarOne (theory M x) := by
  obtain ⟨hd,hr,rv,fit,he,copies,hn,log,paid⟩ := test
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
  let R := jointCharge z (succ P) τ d r e Q
  have oneNZ : nonzero scalarOne ∈ theory M x := by
    ipra_derive []
    exact nonzero_one
  refine ⟨hd,hr,rv,fit,he,copies,hn,oneNZ,oneNZ,log,?_⟩
  apply (split_fees_iff gen s t B I k N c.mesh c.horizon z (succ P) τ d r
    (dimensions e k) G scalarOne scalarOne U (powerBasis e) he).mpr
  have eq := unit_fee_total (S := F.scale) (j := c.mesh) (l := c.horizon) gen rfl e (succ P) G he
  change F.split (monus k r) R (feeRow e (succ P) G scalarOne) ∈ theory M x
  change F.split (monus k r) R G ∈ theory M x at paid
  ipra_derive [eq,paid]
  exact split_of_eq eq paid

#print axioms joint_of_exact
#print axioms exact_of_joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
