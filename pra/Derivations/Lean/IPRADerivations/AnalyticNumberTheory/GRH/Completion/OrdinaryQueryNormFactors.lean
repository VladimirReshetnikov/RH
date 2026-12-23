import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDyadicPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicAbsoluteBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicMinimalFees

/-! # A determinant test using only rational factors and four integer parameters

Choose a rank, a dimension, a common degree and a positive power.
The rational data are one Gram factor and a list of lift factors.
Their values determine the mesh, the index allowance, the signed
threshold at each prime and the least common charge for all lifts.
The two remaining estimates are an upper bound on the Gram factor
and a comparison of the lift logarithms with the common finite sum.

This criterion still requires witnesses at the dominating points. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Products (fact)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed scalarOne)
open RationalLiftCompression (Lift)
open RationalPrimeValuation (nonzero nonzero_right)
open RationalProductNormalization (rootT rootB)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (LiftComparison ScalarLevel Scale)
open SpreadGreedyScalar (translates)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalDeterminantProduct (DyadicLift columnArch columnLimit levelThreshold ordinaryErrors
  principalPrice slotMeshBudget stackThreshold threshold_off threshold_on valuationClearing valuationRow)
open TerminalGainWeight (column)
open TerminalJoinNearBound (rankFraction)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (budget pairs root_room)
open TerminalSourceCredit (count)

namespace OrdinaryInvolutionBounded

structure NormFactors where
  rank : PTm 1
  dimension : PTm 1
  degree : PTm 1
  powerIndex : PTm 1
  gram : PTm 1
  lift : PTm 2

namespace NormFactors

variable (w : NormFactors) (q : Request)

def power := succ w.powerIndex

/-- Only these two projections of the older matrix interface are read
when using the valuation of the rational product directly. -/
def shape : TerminalCorrectedGram.Data 1 := ⟨zero,w.degree,zero,zero,zero,w.dimension,zero,zero,zero⟩

def comparison : LiftComparison :=
  let X : ScalarLevel := ⟨one,scalarOne,scalarOne,zero⟩
  X.comparison (Lift.scalar (RationalDyadicRounding.scalar
    (rootT w.lift w.degree) (rootB w.lift w.degree))) (var 0)

/-- Leave at least 72 units of precision for the harmonic weight estimate. -/
def precisionIndex :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let j := pairs (nearRank X) (auxiliaryRank X)
  num 71 + slotMeshBudget w.dimension (firstLevelPrime s X t) (secondLevelPrime s X t)
    j j w.comparison

def precision := succ (w.precisionIndex q)

def copies := translates q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  (w.precision q) w.dimension one

def original := multiply w.gram (RationalFiniteProduct.product w.lift (nearRank cutoffCoordinate) (var 0))

def normalized := RationalDyadicRounding.normalized w.gram w.lift (rootT w.lift w.degree)
  (rootB w.lift w.degree) w.degree (nearRank cutoffCoordinate) (var 0)

def error :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder (w.precision q)
  ordinaryErrors z w.dimension (firstLevelPrime s cutoffCoordinate t)
    (secondLevelPrime s cutoffCoordinate t)

def fees :=
  let z := principalData q q.tailOrder (w.precision q)
  DyadicLift.minimalFees z w.power (w.copies q) one w.rank w.shape
    (scalarPower w.original w.power) (w.error q)

def price :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.precision q
  let z := principalData q q.tailOrder B
  let h := w.degree*w.power
  let Q := scalarPower w.normalized w.power
  principalPrice s t B (fieldDiscriminant s) (valuationClearing z h) h w.rank
    (valuationRow z Q h w.rank) (succ (denominatorOf Q))

def scale : Scale :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.precision q
  let z := principalData q q.tailOrder B
  let E := levelPower (fullCount s.leftModulus cutoffCoordinate)
  let c := w.price q
  ⟨denominator s cutoffCoordinate t B,fact z.far*E,fact c.horizon,w.degree*w.power,
    count z + succ (denominatorOf (scalarPower w.normalized w.power)),column c.mesh c.horizon⟩

def beta :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.precision q
  let z := principalData q q.tailOrder B
  let S := w.scale q
  budget S.K (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s cutoffCoordinate t B)

def jet :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.precision q
  let z := principalData q q.tailOrder B
  let c := w.price q
  fact z.far*jets s cutoffCoordinate t B (fieldDiscriminant s) c.mesh c.horizon

def units :=
  let z := principalData q q.tailOrder (w.precision q)
  let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
  E*allUnits z (w.scale q).w z.far (var 0)

def gramBound :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.precision q
  let c := w.price q
  let C := columnLimit s t B (fieldDiscriminant s) c.mesh c.horizon
  let H := columnArch s t B w.rank C (ZT.ofNat zero) (ZT.ofNat zero)
  let T := rates H (w.scale q).K w.dimension
  bounded (embed w.gram) (pw (T.numerator w.dimension w.rank) w.degree)
    (pw (T.denominator w.dimension w.rank) w.degree)

def liftBound :=
  let z := principalData q q.tailOrder (w.precision q)
  DyadicLift.absoluteTest z (w.scale q) w.power (w.beta q) (w.jet q) (w.units q)
    w.dimension w.lift (w.fees q)

def tests :=
  le one w.rank ⋏ le w.rank w.dimension ⋏
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) w.rank w.dimension ⋏
    le one w.degree ⋏ nonzero w.original ⋏ w.gramBound q ⋏ w.liftBound q

end NormFactors

def factorNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ w : NormFactors, w.tests q ∈ theory M x

theorem priced_of_factors (y : PTm 1) (tests : factorNorms y) : pricedNorms y := by
  intro M x gen dom
  obtain ⟨w,ok⟩ := tests M x gen dom
  simp only [NormFactors.tests,mem_and_iff] at ok
  obtain ⟨hr,rv,fit,he,live,gram,paid⟩ := ok
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let B := w.precision q
  let z := principalData q q.tailOrder B
  let S := w.scale q
  let F := DyadicLift.priced w.lift w.degree (w.fees q) S (w.beta q) (w.jet q) (w.units q)
  refine ⟨w.precisionIndex q,w.powerIndex,w.copies q,one,w.rank,w.gram,w.lift,w.shape,
    w.fees q,?_,hr,rv,fit,he,?_,live,gram,?_,?_,?_⟩
  · ipra_derive []
    exact le_refl _
  · ipra_derive []
    exact le_refl _
  · ipra_derive []
    exact le_trans (le_add_left _ (num 71)) (le_succ_self _)
  · have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
    have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
    ipra_derive [guard,src,he,hr,rv,live,paid]
    have high : _ ⊢[PRAAx] le (cutoffWithPlaces s t) X :=
      le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
    have hd := (exact_scale s X t B src.andE₁ src.andE₂ high (Common.one_le_succ _)).andE₁
    have room := root_room s X t B (fieldPrime s t) (S.U*S.F) src.andE₁ src.andE₂ high
      (Common.one_le_succ _)
    exact DyadicLift.price_of_absolute z S w.power (w.beta q) (w.jet q) (w.units q)
      w.dimension w.lift (w.fees q) w.degree rfl he hd (le_trans hr rv) room
      (nonzero_right live) paid
  intro p _ _
  constructor
  · intro on
    ipra_derive [on]
    exact F.minimal_gain z w.power (w.copies q) one w.rank w.shape w.gram w.lift
      (w.error q) p (stackThreshold z p) (pw_one_le Common.one_le_two _) (threshold_on z p on) rfl
  intro off
  ipra_derive [off]
  exact F.minimal_gain z w.power (w.copies q) one w.rank w.shape w.gram w.lift
    (w.error q) p (levelThreshold z p) (pw_one_le Common.one_le_two _) (threshold_off z p off) rfl

theorem rh_of_factors_at_cutoff (tests : factorNorms cutoff) : RHDerivable :=
  rh_of_priced_at_cutoff (priced_of_factors cutoff tests)

#print axioms priced_of_factors
#print axioms rh_of_factors_at_cutoff

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
