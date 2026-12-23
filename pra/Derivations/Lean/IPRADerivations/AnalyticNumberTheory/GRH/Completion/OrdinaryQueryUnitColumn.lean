import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryColumnHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedColumn

/-! # The ordinary column calculation at the powered determinant

Use the trivial twist for the fixed Gram determinant. The two finite
corrections are signed functions of the prime. The selected basis and
the fixed tables determine the price independently of the observation
precision, so the maximal column rate can be chosen before sampling.
-/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_imp_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalDeterminantProduct (valuationClearing valuationRow principalPrice columnArch columnLimit
  column_limit chartFees chartHeightTest)
open TerminalLatticeSample (coefficientRank fieldInput grid)
open TerminalLatticeSample.Pairing (certified)
open TerminalRateAccount (margins rates)
open TerminalRateClearing (denominator exact_scale)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}
variable (q : Request) (m P e : PTm 1) (ξ : OrbitWitness) (C : PTm 1)

/-- Keep the given action, source, cut, trace and number of columns.
The three positive parameters are specified by their predecessors. -/
def sizedFrame (m P e : PTm 1) (ξ : OrbitWitness) : OrbitWitness :=
  let a := { ξ.frame.trace with degree := succ e }
  { ξ with M := succ m, frame := { ξ.frame with trace := a, power := succ P } }

theorem sized_coset (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) :
    let w := framedOrbit q m P e L a
    sizedFrame m P e w = w := rfl

def unitOrbit : OrbitWitness :=
  let s := q.movingInputs
  (sizedFrame m P e ξ).pairedUnitOrbit s (movingOrder q.tailOrder) (fieldDiscriminant s) C

theorem unit_frame :
    let g := unitOrbit q m P e ξ C
    sizedFrame m P e g = g := rfl

variable (J : LiftRows) (i u : PTm 1)

def unitColumnTests :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let w := sizedFrame m P e ξ
  let o := w.pairedOrbit s t I C
  let g := unitOrbit q m P e ξ C
  let r := w.selectedRank s t I
  let v := w.frame.trace.columns
  let frame := (g.withBasis s t I).frame
  let f := orbitLiftInput q g J
  let A := f.chart r
  let h := A.clearing
  let Q := scalarPower (f.field.q r) (succ P)
  let B := succ m
  let z := principalData q q.tailOrder B
  let extra := succ (denominatorOf Q)
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let K := denominator s cutoffCoordinate t B
  let d := columnLimit s t B I c.mesh c.horizon
  let b := columnArch s t B r d (ZT.ofNat zero) (ZT.ofNat zero)
  let margin := margins b K v o.fillingCap
  lt i (succ e) ⋏ certified ξ.frame.trace.generator C (succ e) i ⋏
    fieldInput w.profile w.frame.cut r ⋏ coefficientRank frame.trace frame.cut r ⋏
    le (grid frame.trace frame.cut r (rates b K v) margin) u ⋏
    o.polynomialSides s t I u K b.short (o.responseRate s t I K b.covolume) ⋏
    chartFees s t B I v (count z+extra) c.mesh c.horizon A (ZT.ofNat zero) (ZT.ofNat zero)

theorem height_of_unit_column
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x)
    (raw : orbitAt q (sizedFrame m P e ξ) ∈ theory M x)
    (tests : unitColumnTests q m P e ξ C J i u ∈ theory M x) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let w := sizedFrame m P e ξ
    let r := w.selectedRank s t I
    let g := unitOrbit q m P e ξ C
    let f := orbitLiftInput q g J
    let Q := scalarPower (f.field.q r) (succ P)
    (nonzero Q ⋏ chartHeightTest s t (succ m) I Q r w.frame.trace.columns (f.chart r)) ∈ theory M x := by
  intro s t I w r g f Q
  let B := succ m
  let K := denominator s cutoffCoordinate t B
  let o := w.pairedOrbit s t I C
  let z := principalData q q.tailOrder B
  let h := (f.chart r).clearing
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r)
    (succ (denominatorOf Q))
  let d := columnLimit s t B I c.mesh c.horizon
  let b := columnArch s t B r d (ZT.ofNat zero) (ZT.ofNat zero)
  let margin := margins b K w.frame.trace.columns o.fillingCap
  have ranks := mem_imp_iff.mp (of_derivation (ipra_uses [guard]) (ranks_at_orbit q w hN)) raw
  refine height_of_column_observations q g J d (ZT.ofNat zero) (ZT.ofNat zero) margin u
    hN guard ranks ?_
  have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  ipra_derive [src,guard,ranks,orbit := raw,tests]
  have places := le_trans (le_add_right (cutoffWithPlaces s t) _)
    (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hK := (exact_scale s cutoffCoordinate t B src.andE₁ src.andE₂ places ranks.andE₁).andE₁
  have lim := (column_limit s t B I c.mesh c.horizon (query_modulus q) src.andE₁ places).1
  have rank := ranks.andE₂.andE₂
  dsimp only [unitColumnTests] at tests
  ipra_rcases tests as ⟨hi,conj,field,regular,fit,poly,fees⟩
  have obs := w.sample_of_paired_polynomials s t I C i u K b.covolume b.short orbit hi conj
    hK (.andI rank.andE₁ rank.andE₂.andE₁) field regular fit poly
  exact .andI obs (.andI lim fees)

#print axioms sized_coset
#print axioms unit_frame
#print axioms height_of_unit_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
