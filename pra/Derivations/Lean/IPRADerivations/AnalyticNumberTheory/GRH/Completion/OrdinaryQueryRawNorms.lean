import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicPooledGain

/-! # An ordinary query on an unscaled product of rational factors

The two level primes determine the common error at finite primes.
Their size and the total cost of this error follow from the supply
guard. The upper bounds use separate rational factors. Only the
finite estimates and nonvanishing use the whole original product. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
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
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (Scale)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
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
open TerminalRateHeckeBudget (budget pairs pooled_geometry)
open TerminalSourceCredit (count)

namespace OrdinaryInvolutionBounded

def rawTests (q : Request) (m P τ d r R : PTm 1) (f : PTm 2) (a : TerminalCorrectedGram.Data 1) (F : DyadicLift)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let U := F.scaled R f a.degree z.lifts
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
  let C := columnLimit s t B I c.mesh c.horizon
  let H := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  let T := rates H D v
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r v ∈ Ω ∧ rankFraction s X t r v ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le (τ*d) (copiesAt s t B v d) ∈ Ω ∧
    nonzero (F.raw R f z.lifts) ∈ Ω ∧ RationalProductNormalization.factorCaps f F.top F.bottom a.degree z.lifts F.u ∈ Ω ∧
    bounded (embed R) (pw (T.numerator v r) a.degree) (pw (T.denominator v r) a.degree) ∈ Ω ∧
    le (slotMeshBudget v q₁ q₂ j j F.comparison) B ∈ Ω ∧
    F.prices z.lifts D ∈ Ω ∧ F.originalTests z S β J Y v ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      ((smallNonsplit z.twist p z.far ≐ one) ∈ Ω →
        F.localBound z (succ P) τ d r a R f δ p (stackThreshold z p) ∈ Ω) ∧
      ((smallNonsplit z.twist p z.far ≐ zero) ∈ Ω →
        F.localBound z (succ P) τ d r a R f δ p (levelThreshold z p) ∈ Ω)

def rawNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P τ d r R : PTm 1) (f : PTm 2) (a : TerminalCorrectedGram.Data 1) (F : DyadicLift),
      rawTests q m P τ d r R f a F (theory M x)

theorem dyadic_of_raw (y : PTm 1) (tests : rawNorms y) : dyadicNorms y := by
  intro M x gen dom
  obtain ⟨m,P,τ,d,r,R,f,a,F,hd,hr,rv,fit,he,copies,live,caps,gram,funded,prices,lifts,bounds⟩ :=
    tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let X := cutoffCoordinate
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let h := a.degree*succ P
  let U := F.scaled R f a.degree z.lifts
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let v := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let D := denominator s X t B
  let E := levelPower (fullCount s.leftModulus X)
  let S : Scale := ⟨D,fact z.far*E,fact c.horizon,h,N,column c.mesh c.horizon⟩
  let q₁ := firstLevelPrime s X t
  let q₂ := secondLevelPrime s X t
  let δ := ordinaryErrors z v q₁ q₂
  let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s X t B)
  let J := fact z.far*jets s X t B I c.mesh c.horizon
  let Y := E*allUnits z (column c.mesh c.horizon) z.far (var 0)
  let C := columnLimit s t B I c.mesh c.horizon
  let H := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  have geo : (le two q₁ ⋏ le two q₂ ⋏ le one z.lifts ⋏ le one D ⋏
      δ.fits (pw X (num 34)) v z.far) ∈ theory M x := by
    ipra_derive [guard,src]
    have large := guard.andE₂.andE₂
    have div := guard.andE₂.andE₁
    have high : _ ⊢[PRAAx] le (cutoffWithPlaces s t) X :=
      le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
    have orders := level_primes s X t (query_modulus q) src large div
    have h₁ := orders.andE₁.andE₁.andE₁
    have h₂ := orders.andE₁.andE₂.andE₁
    have hd := (exact_scale s X t B src.andE₁ src.andE₂ high (Common.one_le_succ _)).andE₁
    have size := pooled_geometry s X t B (fieldPrime s t) v q₁ q₂ src.andE₁ src.andE₂ high
      (Common.one_le_succ _) h₁ h₂ orders.andE₂.andE₁.andE₁.andE₂ orders.andE₂.andE₁.andE₂.andE₂ (by
        rw [show s.leftModulus = num 18480 from query_modulus q]
        exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring))
    ipra_rcases size as ⟨hg,cap,fee,hm⟩
    exact .andI h₁ (.andI h₂ (.andI hm (.andI hd (.andI hg (.andI cap fee)))))
  refine ⟨m,P,τ,d,r,U,a,F.pooled δ h,hd,hr,rv,fit,he,copies,?_,?_,funded,prices,?_,?_⟩
  · ipra_derive [prices,live]
    exact F.scaled_nonzero R f a.degree z.lifts prices live
  · ipra_derive [geo,prices,live,caps,gram]
    exact F.scaled_log R f a.degree z.lifts (succ P) v r H geo.andE₂.andE₂.andE₂.andE₁
      prices live caps gram
  · ipra_derive [geo,lifts]
    exact F.pooled_tests z S β J Y v δ c.mesh c.horizon (pw X (num 34)) rfl rfl
      geo.andE₂.andE₂.andE₂.andE₂ lifts
  intro p hi hp
  obtain ⟨on,off⟩ := bounds p hi hp
  refine ⟨fun active => Or.inl ?_,fun inactive _ => Or.inl ?_⟩
  · have low := on active
    ipra_derive [hp,geo,prices,live,low]
    exact F.pooled_gain z (succ P) τ d r a R f δ p (stackThreshold z p) S hp
      geo.andE₁ geo.andE₂.andE₁ geo.andE₂.andE₂.andE₁ prices live low
  have low := off inactive
  ipra_derive [hp,geo,prices,live,low]
  exact F.pooled_gain z (succ P) τ d r a R f δ p (levelThreshold z p) S hp
    geo.andE₁ geo.andE₂.andE₁ geo.andE₂.andE₂.andE₁ prices live low

theorem rh_of_raw_at_cutoff (tests : rawNorms cutoff) : RHDerivable :=
  rh_of_dyadic_norms_at_cutoff (dyadic_of_raw cutoff tests)

#print axioms dyadic_of_raw
#print axioms rh_of_raw_at_cutoff

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
