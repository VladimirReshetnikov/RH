import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointTotal

/-! # Express the two height tests using only the combined total

The scale and the two allowances depend on the source and the dimensions.
In the joint inequality the gamma row enters only through its signed total. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (Scale total splitBudget split_iff)
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (chartFees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateHeckeBudget (budget lift)

structure FeeLimits where
  scale : Scale
  gamma : PTm 1
  volume : ZT 1

def feeLimits (s : Inputs) (t B I k N j l h : PTm 1) : FeeLimits :=
  let x := cutoffCoordinate
  let z := data s x t B (level s x t I)
  let D := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact z.far*E*fact l
  let β := budget D T z.lifts z.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B I j l
  let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) z.rank β Δ
  ⟨⟨D,fact z.far*E,fact l,h,N,column j l⟩,T*z.base,
    ZT.ofNat k*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H)⟩

def FeeLimits.split (F : FeeLimits) (u : PTm 1) (R A : ZB) :=
  splitBudget F.scale u (total F.scale R) (total F.scale A) (ZT.ofNat F.gamma) F.volume

theorem split_fees_iff {M : PRAModel} {x : M.V} (gen : Generated M x)
    (s : Inputs) (t B I k N j l : PTm 1) (z : SourceData) (P τ d r : PTm 1)
    (a : Data 1) (G : ZB) (g v U : PTm 1) (basis : PTm 2)
    (he : le one a.degree ∈ theory M x) :
    let V := exactVolume z P τ d r a G g v U
    let b := (multiplierInput z P τ d a G V g v basis).chart r
    let F := feeLimits s t B I k N j l (a.degree*P)
    let R := jointCharge z P τ d r a.degree (scalarPower U P)
    chartFees s t B I k N j l b (ZT.ofNat zero) (ZT.ofNat zero) ∈ theory M x ↔
      F.split (a.auxiliary r) R (feeRow a.degree P G g) ∈ theory M x := by
  intro V b F R
  have eq := joint_total (S := F.scale) (j := j) (l := l) gen rfl z P τ d r a G g v U he
  constructor
  · intro paid
    ipra_derive [eq,paid]
    exact (split_iff eq).mp paid
  · intro paid
    ipra_derive [eq,paid]
    exact (split_iff eq).mpr paid

#print axioms split_fees_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
