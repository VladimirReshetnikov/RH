import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMeasuredRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormHeights

/-! # Input prices for the two norm models

The unpadded row table and its archimedean cost are the same ones
used in the level and local lattice comparisons. Choose the reserve
from the two window primes and the actual norm numerators and
denominators before evaluating either of the indexed tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.RationalDivision (reciprocal)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FactorialSupport (ratioBelow below_of_lt ratio_of_below)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Evaluation Projection Scale atIndex at_index indexed binaryPrice bound realAt combine row)
open TerminalDeterminantProduct (units primeMajorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

structure PriceInputs where
  norm : NormInput
  projection : Projection 2
  aux : Evaluation
  ram : Evaluation
  auxMatrix : PTm 2
  auxExponent : PTm 2
  ramMatrix : PTm 2
  ramExponent : PTm 2
  auxValue : PTm 2
  ramValue : PTm 2
  offset : PTm 2
  scaleLeft : PTm 1
  scaleRight : PTm 1
  imageBound : PTm 1
  compare : ZT 1
  charges : ZB
  cost : ZB
  rows : ZB

namespace PriceInputs

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (d : NormModels) (s : Inputs) (t B D r : PTm 1)
  (z : Chart) (v q₁ q₂ : PTm 1)

def reserved : ReservedParts :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let H := I.norm.flat s x q₁ q₂
  let Z := digits s x t B p + I.norm.reserve o.lifts (quo o.rank two) H
  ⟨ratioParts I.norm I.projection I.auxValue I.ramValue I.compare I.charges, I.cost, I.rows, Z⟩

def comparisonTests :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let n := quo o.rank two
  let y := reserveChart z (d.extra s t B o z v (I.reserved s t B D q₁ q₂))
  let c := schedule s x t B p D r y
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact c.horizon
  let S := (scale o z K E c.mesh c.horizon).index
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  bound S I.compare I.charges (ZT.ofNat (atIndex v*(num 3*
    arch (atIndex T) (atIndex o.placeCount) (atIndex o.lifts) (atIndex o.base)+
    atIndex (auxiliaryRank x)*atIndex β))) ⋏
  zle (realAt I.cost) I.compare ⋏
  primeMajorant (row I.rows one) (combine I.charges
    (ratioFees I.norm I.projection (succ I.offset) I.ramValue (atIndex n) (atIndex o.lifts))
    (atIndex v)) S.N

/-- Only the two local allowances are used from the ramified families.
They can be checked directly or derived from the matrix observations. -/
def allowanceTests :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let n := quo o.rank two
  let Q := I.imageBound
  let N := atIndex (z.extent o)
  let c := atIndex z.clearing
  twoAllowances (scale o z one one one one) I.auxValue I.ramValue
    (pairedOrder q₁ q₂ (num 4)) o.lifts n ⋏
  (le one Q ⋏ le Q (pw two (c*atIndex (digits s x t B p)))) ⋏
  I.projection.tests (atIndex n) N Q ⋏
  I.comparisonTests d s t B D r z v q₁ q₂

def liftTests :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let n := quo o.rank two
  let Q := I.imageBound
  let N := atIndex (z.extent o)
  let c := atIndex z.clearing
  I.aux.observations I.auxMatrix I.auxExponent (reciprocal I.auxValue)
    (atIndex q₁) (atIndex q₂) (atIndex n) N c ⋏
  I.ram.observations I.ramMatrix I.ramExponent I.ramValue
    (atIndex q₁) (atIndex q₂) (num 5*atIndex o.lifts) N c ⋏
  (le one Q ⋏ le Q (pw two (c*atIndex (digits s x t B p)))) ⋏
  I.projection.tests (atIndex n) N Q ⋏
  I.comparisonTests d s t B D r z v q₁ q₂

def pairTestsWith (support : Fm PTm 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let y := reserveChart z (d.extra s t B o z v (I.reserved s t B D q₁ q₂))
  let c := schedule s x t B p D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  let S' := S.index.index
  let Z := digits s x t B p
  I.norm.flatTestsWith s x q₁ q₂ S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) c.mesh c.horizon (periodAt s x t D c.mesh c.horizon) E (two*(S'.U*S'.F)) support ⋏
  binaryPrice S' (multiply I.scaleLeft I.scaleRight) (atIndex (pred (two*atIndex Z))) ⋏
  Projection.pairedTests S' I.projection I.auxValue (sndB (sndB (units o)))
    I.scaleLeft I.scaleRight (atIndex (atIndex (fact o.far)))

def pairTests :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  I.pairTestsWith d s t B D r z v q₁ q₂ (lt I.norm.mainNum (atIndex (atIndex (z.extent o))))

def supportedPairs :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  I.pairTestsWith d s t B D r z v q₁ q₂
    (ratioBelow I.norm.mainNum I.norm.mainDen (atIndex (atIndex (z.extent o))))

theorem supported_of_pairs (h : Γ ⊢[PRAAx] I.pairTests d s t B D r z v q₁ q₂) :
    Γ ⊢[PRAAx] I.supportedPairs d s t B D r z v q₁ q₂ := by
  have h₀ := h.andE₁
  have h₁ := h₀.andE₂.andE₂.andE₂
  have h₂ := h₁.andE₂
  have pos := h₁.andE₁.andE₂.andE₂.andE₁
  have range := ratio_of_below I.norm.mainDen pos (below_of_lt pos h₂.andE₂.andE₂)
  exact .andI (.andI h₀.andE₁ (.andI h₀.andE₂.andE₁ (.andI h₀.andE₂.andE₂.andE₁
    (.andI h₁.andE₁ (.andI h₂.andE₁ (.andI h₂.andE₂.andE₁ range)))))) h.andE₂

theorem prices_of_allowances
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11))) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex (quo o.rank two))
    (Δ ⊢[PRAAx] I.allowanceTests d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] I.supportedPairs d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] d.prices s t B D r z v (I.reserved s t B D q₁ q₂)) := by
  intro x o Δ Λ lifts pairs
  dsimp only [allowanceTests,comparisonTests] at lifts
  dsimp only [supportedPairs,pairTestsWith] at pairs
  ipra_rcases lifts as ⟨tests,price,image,cmp,real,finite⟩
  have norm := pairs.andE₁
  have scalar := pairs.andE₂.andE₁
  have pair := pairs.andE₂.andE₂
  let y := reserveChart z (d.extra s t B o z v (I.reserved s t B D q₁ q₂))
  let c := schedule s x t B (level s x t D) D r y
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E c.mesh c.horizon
  let H := I.norm.flat s x q₁ q₂
  let R := two*(S.index.index.U*S.index.index.F)
  let F := algebraicFamily s x t B z
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hn : Γ ⊢[PRAAx] le one S.N :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  have range : Λ ⊢[PRAAx] le one S.index.index.N := by
    simpa only [Λ,Δ,Scale.index,atIndex,scalarAt,subst_le,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts hn)
  have read := I.norm.supported_readings s x t q₁ q₂ o.lifts (quo o.rank two) S
    (length o.places) o.base (offWeight x o.far o.base) (fact o.far) c.mesh c.horizon
    (periodAt s x t D c.mesh c.horizon) E R sources.andE₁ sources.andE₂ high hq hp qwin pwin range norm
  exact measured_parts s x t B D r v z F F d.F.count d.H.count I.norm I.projection I.offset
    I.auxValue I.ramValue I.scaleLeft I.scaleRight I.imageBound H (succ R) (pred S.index.index.N) I.norm.mainNum
    (I.norm.size H) I.compare I.charges I.cost I.rows left right sources.andE₁ sources.andE₂ large div hB degree
    bounds hq hp qwin pwin tests (le_refl _) read price image scalar pair cmp real finite

theorem prices_supported
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11))) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex (quo o.rank two))
    (Δ ⊢[PRAAx] I.liftTests d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] I.supportedPairs d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] d.prices s t B D r z v (I.reserved s t B D q₁ q₂)) := by
  intro x o Δ Λ lifts pairs
  have tests := two_of_observations (m := o.lifts) (n := quo o.rank two)
    (scale o z one one one one) hq hp lifts.andE₁ lifts.andE₂.andE₁
  exact I.prices_of_allowances d s t B D r z v q₁ q₂ left right sources large div hB degree bounds
    hq hp qwin pwin (.andI tests lifts.andE₂.andE₂) pairs

theorem prices
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11))) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex (quo o.rank two))
    (Δ ⊢[PRAAx] I.liftTests d s t B D r z v q₁ q₂) →
    (Λ ⊢[PRAAx] I.pairTests d s t B D r z v q₁ q₂) →
    (Δ ⊢[PRAAx] d.prices s t B D r z v (I.reserved s t B D q₁ q₂)) := by
  intro x o Δ Λ lifts pairs
  exact I.prices_supported d s t B D r z v q₁ q₂ left right sources large div hB degree bounds
    hq hp qwin pwin lifts (I.supported_of_pairs d s t B D r z v q₁ q₂ pairs)

#print axioms prices_of_allowances
#print axioms prices_supported
#print axioms prices

end PriceInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
