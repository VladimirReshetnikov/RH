import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRoundedPowerLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMultiplierRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDyadicFees

/-! # The two actual level primes and a local auxiliary power

The two level primes, the number of scalar factors and the two
multiplier rows are computed from the ordinary query and lift data.
Test valuations directly for a product of rational norms. For the
determinant of one multiplication matrix one may instead lose b
units in an auxiliary power b + 1. The mesh stays fixed.
Constructing suitable Gram and lift data remains a hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open Products (fact)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalCyclicAction renaming power → matrixPower
open RationalLocalLattice (scaledLattice rounded_product_floor)
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (Scale dyadicFamily squareRow)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalDeterminantProduct (DyadicLift atThresholds chartFees chartLogBound chart_fees_of_dyadic
  columnArch columnLimit principalPrice slotMeshBudget valuationClearing valuationRow)
open TerminalGainWeight (column)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (multiplierGain multiplierInput multiplierTarget)
open TerminalIndexStack (powerBasis)
open TerminalJoinNearBound (rankFraction)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (ProductData budget pairs)
open TerminalSourceCredit (count)

namespace OrdinaryInvolutionBounded

def powerTest (z : SourceData) (P τ d r : PTm 1) (a : TerminalCorrectedGram.Data 1)
    (G V : ZB) (g v p b : PTm 1) (w : ZT 1) :=
  let e := a.degree
  let t := multiplierTarget z P τ d r a G V p w
  let X := scaleMat (multiply (scalarPower g (a.auxiliary r)) v) (a.A r) e e
  scaledLattice p (matrixPower X e (e*(P*succ b))) e (ZT.ofNat (succ b)*t-ZT.ofNat b)

def dyadicTests (q : Request) (m P τ d r U : PTm 1) (a : TerminalCorrectedGram.Data 1) (F : DyadicLift)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let v := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let D := denominator s X t B
  let E := levelPower (fullCount s.leftModulus X)
  let S : Scale := ⟨D,fact z.far*E,fact c.horizon,h,N,column c.mesh c.horizon⟩
  let j := pairs z.lifts (auxiliaryRank X)
  let q₁ := firstLevelPrime s X t
  let q₂ := secondLevelPrime s X t
  let W := F.comparison.withOrders q₁ q₂
  let R := dyadicFamily D (monus z.far two) h
  let A : ProductData := ⟨R,j,F.terms z S v,F.cost,F.rows⟩
  let G := squareRow R j
  let V := A.table z v
  let g := (W.ratios.auxiliary j).multiplier j
  let v₀ := (W.correction j).q v z.lifts
  let f := multiplierInput z (succ P) τ d a G V g v₀ (powerBasis a.degree)
  let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s X t B)
  let J := fact z.far*jets s X t B I c.mesh c.horizon
  let Y := E*allUnits z (column c.mesh c.horizon) z.far (var 0)
  let C := columnLimit s t B I c.mesh c.horizon
  let H := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r v ∈ Ω ∧ rankFraction s X t r v ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le (τ*d) (copiesAt s t B v d) ∈ Ω ∧
    nonzero U ∈ Ω ∧ chartLogBound U (succ P) a.degree (a.auxiliary r) D H ∈ Ω ∧
    le (slotMeshBudget v q₁ q₂ j j F.comparison) B ∈ Ω ∧
    F.prices z.lifts D ∈ Ω ∧ F.tests z S β J Y v ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      atThresholds z Q h r p (f.chart r).combined Ω
        (fun w => multiplierGain z (succ P) τ d r a G V g v₀ U p w ∈ Ω ∨
          U = a.q r ∧ ∃ b : PTm 1, powerTest z (succ P) τ d r a G V g v₀ p b w ∈ Ω)

def dyadicNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P τ d r U : PTm 1) (a : TerminalCorrectedGram.Data 1) (F : DyadicLift),
      dyadicTests q m P τ d r U a F (theory M x)

theorem multipliers_of_dyadic (y : PTm 1) (tests : dyadicNorms y) : multiplierNorms y := by
  intro M x gen dom
  obtain ⟨m,P,τ,d,r,U,a,F,hd,hr,rv,fit,he,copies,hn,log,funded,prices,lifts,powers⟩ :=
    tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let v := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let D := denominator s X t B
  let E := levelPower (fullCount s.leftModulus X)
  let S : Scale := ⟨D,fact z.far*E,fact c.horizon,h,N,column c.mesh c.horizon⟩
  let j := pairs z.lifts (auxiliaryRank X)
  let q₁ := firstLevelPrime s X t
  let q₂ := secondLevelPrime s X t
  let W := F.comparison.withOrders q₁ q₂
  let R := dyadicFamily D (monus z.far two) h
  let A : ProductData := ⟨R,j,F.terms z S v,F.cost,F.rows⟩
  let G := squareRow R j
  let V := A.table z v
  let g := (W.ratios.auxiliary j).multiplier j
  let v₀ := (W.correction j).q v z.lifts
  let f := multiplierInput z (succ P) τ d a G V g v₀ (powerBasis a.degree)
  let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s X t B)
  let J := fact z.far*jets s X t B I c.mesh c.horizon
  let Y := E*allUnits z (column c.mesh c.horizon) z.far (var 0)
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have paid : (nonzero g ⋏ nonzero v₀ ⋏
      chartFees s t B I v N c.mesh c.horizon (f.chart r) (ZT.ofNat zero) (ZT.ofNat zero))
      ∈ theory M x := by
    have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
    have disc := of_derivation (ipra_uses [guard]) (field_of_supply q q.tailOrder hN)
    ipra_derive [guard,src,disc,hr,rv,he,funded,prices,lifts]
    have large := guard.andE₂.andE₂
    have div := guard.andE₂.andE₁
    have orders := level_primes s X t (query_modulus q) src large div
    exact chart_fees_of_dyadic s t B I (succ P) τ d r U a (powerBasis a.degree) F q₁ q₂
      (query_modulus q) (query_right_modulus q) src large div (.andI disc.andE₁ disc.andE₂.andE₁)
      (le_trans hr rv) he orders.andE₁.andE₁.andE₁ orders.andE₁.andE₂.andE₁
      orders.andE₂.andE₁.andE₁.andE₂ orders.andE₂.andE₁.andE₂.andE₂ funded prices lifts
  have hg : nonzero g ∈ theory M x := paid.1
  have hv : nonzero v₀ ∈ theory M x := paid.2.1
  refine ⟨m,P,τ,d,r,U,a,G,V,g,v₀,hd,hr,rv,fit,he,copies,hn,hg,hv,log,paid.2.2,?_⟩
  intro p hi hp
  refine (powers p hi hp).mono ?_
  rintro w (gain | ⟨rfl,b,stable⟩)
  · exact gain
  ipra_derive [hp,he,hn,hg,hv,stable]
  exact rounded_product_floor p (a.A r) a.degree (succ P) g (a.auxiliary r) v₀ b
    (multiplierTarget z (succ P) τ d r a G V p w) hp he hn hg hv stable

theorem rh_of_dyadic_norms_at_cutoff (tests : dyadicNorms cutoff) : RHDerivable :=
  rh_of_multipliers_at_cutoff (multipliers_of_dyadic cutoff tests)

#print axioms multipliers_of_dyadic
#print axioms rh_of_dyadic_norms_at_cutoff

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
