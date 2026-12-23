import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRawNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicRootPrices
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # An ordinary query with computed dyadic prices

The unscaled product and the degree determine all the ratios before
the principal mesh is chosen. The mesh then determines the harmonic
prices and the three inverse allowances. Only one signed row remains
to be supplied for the lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Primes (prime)
open Products (fact)
open RHEndpointUnit (cutoff)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (nonzero)
open RationalProductNormalization (rootT rootB)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (Scale)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalDeterminantProduct (DyadicLift columnArch columnLimit levelThreshold
  ordinaryErrors principalPrice slotMeshBudget stackThreshold valuationClearing valuationRow)
open TerminalGainWeight (column)
open TerminalIndexCofinal (copiesAt)
open TerminalJoinNearBound (rankFraction)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (budget pairs)
open TerminalSourceCredit (count)

namespace OrdinaryInvolutionBounded

theorem modulus_six {Γ : List (Fm PTm 1)} (q : Request) :
    Γ ⊢[PRAAx] dvd (num 6) q.movingInputs.leftModulus := by
  rw [query_modulus q]
  exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)

def pricedTests (q : Request) (m P τ d r R : PTm 1) (f : PTm 2) (a : TerminalCorrectedGram.Data 1) (A : ZB)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let U := RationalDyadicRounding.normalized R f (rootT f a.degree) (rootB f a.degree)
    a.degree z.lifts (var 0)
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
  let δ := ordinaryErrors z v q₁ q₂
  let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s X t B)
  let J := fact z.far*jets s X t B I c.mesh c.horizon
  let Y := E*allUnits z (column c.mesh c.horizon) z.far (var 0)
  let F := DyadicLift.priced f a.degree A S β J Y
  let C := columnLimit s t B I c.mesh c.horizon
  let H := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  let T := rates H D v
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r v ∈ Ω ∧ rankFraction s X t r v ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le (τ*d) (copiesAt s t B v d) ∈ Ω ∧
    nonzero (F.raw R f z.lifts) ∈ Ω ∧
    bounded (embed R) (pw (T.numerator v r) a.degree) (pw (T.denominator v r) a.degree) ∈ Ω ∧
    le (slotMeshBudget v q₁ q₂ j j F.comparison) B ∈ Ω ∧
    F.priceTest z S β J Y v ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      ((smallNonsplit z.twist p z.far ≐ one) ∈ Ω →
        F.localBound z (succ P) τ d r a R f δ p (stackThreshold z p) ∈ Ω) ∧
      ((smallNonsplit z.twist p z.far ≐ zero) ∈ Ω →
        F.localBound z (succ P) τ d r a R f δ p (levelThreshold z p) ∈ Ω)

def pricedNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P τ d r R : PTm 1) (f : PTm 2) (a : TerminalCorrectedGram.Data 1) (A : ZB),
      pricedTests q m P τ d r R f a A (theory M x)

theorem raw_of_priced (y : PTm 1) (tests : pricedNorms y) : rawNorms y := by
  intro M x gen dom
  obtain ⟨m,P,τ,d,r,R,f,a,A,hd,hr,rv,fit,he,copies,live,gram,funded,check,bounds⟩ :=
    tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let U := RationalDyadicRounding.normalized R f (rootT f a.degree) (rootB f a.degree)
    a.degree z.lifts (var 0)
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let v := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let D := denominator s X t B
  let E := levelPower (fullCount s.leftModulus X)
  let S : Scale := ⟨D,fact z.far*E,fact c.horizon,h,N,column c.mesh c.horizon⟩
  let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s X t B)
  let J := fact z.far*jets s X t B I c.mesh c.horizon
  let Y := E*allUnits z (column c.mesh c.horizon) z.far (var 0)
  let F := DyadicLift.priced f a.degree A S β J Y
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  have full : (RationalProductNormalization.factorCaps f F.top F.bottom a.degree z.lifts F.u ⋏
      F.prices z.lifts D ⋏ F.originalTests z S β J Y v) ∈ theory M x := by
    ipra_derive [guard,src,he,live,check]
    have high : _ ⊢[PRAAx] le (cutoffWithPlaces s t) X :=
      le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
    have hD := (exact_scale s X t B src.andE₁ src.andE₂ high (Common.one_le_succ _)).andE₁
    have pos := (cofinal_count_bounds s X t high src.andE₁.andE₁ (modulus_six q)).andE₁
    have hT : _ ⊢[PRAAx] le one (S.U*S.F) :=
      Common.one_le_mul _ _ (Common.one_le_mul _ _ (factorial_positive z.far)
        (Common.one_le_mul _ _ Common.one_le_two pos)) (factorial_positive c.horizon)
    exact DyadicLift.priced_tests f a.degree A S β J Y z v R he hD hT live check
  obtain ⟨caps,rest⟩ := mem_and_iff.mp full
  obtain ⟨prices,lifts⟩ := mem_and_iff.mp rest
  exact ⟨m,P,τ,d,r,R,f,a,F,hd,hr,rv,fit,he,copies,live,caps,gram,funded,prices,lifts,bounds⟩

theorem rh_of_priced_at_cutoff (tests : pricedNorms cutoff) : RHDerivable :=
  rh_of_raw_at_cutoff (raw_of_priced cutoff tests)

#print axioms modulus_six
#print axioms raw_of_priced
#print axioms rh_of_priced_at_cutoff

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
