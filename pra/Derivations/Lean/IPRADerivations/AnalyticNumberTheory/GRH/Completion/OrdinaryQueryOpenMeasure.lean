import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBudgets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOpenClock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenMeasure
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGauge

/-! # Both open-cell size bounds for the ordinary query

Use the same root and π observations as in the dimension proof.
The pair numerator counts labels times classes. The two weighted
place blocks and the inverse covolume are computed here. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank halfGap)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadLinkFactors (numerator denominator)
open SpreadNeighborQuarter (Charts)

open LeanProofs.IPRA.Analysis
open PairedDiscriminants (PairRow Cut)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open FinalLevelPiBracket (piNum piDen)
open private pi_num_bounds from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPiBracket
open SpreadLinkFilling (bessel)

theorem open_measure_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (row : PairRow 1) (cut : Cut 1) (scale den count : PTm 2)
    (R m L B C T d H A E Z : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let w := offWeight x (farCutoff s x j) b
    let u := length (fixedPlaces s x j)
    let M := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let q := first s.twist M b width
    let p := second s.twist M b width
    let ρ := rank (nearRank x)
    let k := sourceRank x
    let P := numerator (fieldDiscriminant s) f (rootScale s) (piStep s)
    let Q := denominator (rootScale s) (piStep s)
    let N := fieldPrime s j
    let z := piNum (piStep s)
    let v := piDen (piStep s)
    let data : Frame.PlaceData := ⟨ρ,k,N,b,w,u,halfGap x,z,v,scale,den,count⟩
    let table := data.table
    let y : PTm 1 := var 0
    let step := dimensionStep s j c R m L B C
    let a := {row with M := q*p, N := N, k := k, f := f}
    let W := pw N (k*f)
    let D := Frame.divisor P Q b w (halfGap x) u k f ρ
    let X := Frame.amount B m C N P Q b k f ρ
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶
      symmetric H m ⟶ positivePivots H m ⟶ matEq (matAdd A E m m) Z m m ⟶
      le cut.rank ρ ⟶ le cut.term (pw b (num 270*pw (succ ρ) two*f)) ⟶
      le one cut.index ⟶ lt (pw N f*cut.minor) cut.term ⟶ le one (T*d) ⟶ le one L ⟶
      le T (bessel q p k f ρ B) ⟶ le (d*C) m ⟶ le (ap2 (prodF count) f y) C ⟶
      data.scales f y ⟶
      a.principal cut H m A (succ ρ)
        (ap2 (prodF table.top) f y*table.measureNum y N k f ρ v Q)
        (ap2 (prodF table.bottom) f y*table.measureDen y (q*p) k f ρ z P) ⟶
      a.error H m E b ⟶
      a.localSize cut H Z m (T*d) D (pw b (k*f)) (W*X) ⋏
      a.localSize cut H Z m (T*d) L (pw b (k*f)) (W*(R*(m*m))) := by
  intro s x j f b w u M width q p ρ k P Q N z v data table y step a W D X
  have budget := frame_budgets_of_supply r t c hN R m L B C
  have gauge := gauge_parameters_of_supply r t hN
  have capacity := SpreadPairCofinal.capacity s x j (r.supply_large t)
  have sync := clocks_of_supply r t hN
  have clock := open_clock_of_supply r t hN
  have hv : [r.supplyGuard t] ⊢[PRAAx] le one v :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos _)
  have pi := pi_num_bounds (Γ := [r.supplyGuard t]) (piStep s)
  have hz := le_trans (Common.one_le_mul _ _ Common.one_le_two hv) pi.andE₁
  ipra_enter [geom,card,sh,ph,sum,hj,cap,hi,large,hp,hl,ht,rows,coord,scales,main,tail]
    with [budget,gauge,capacity,sync,clock,hv,pi,hz]
  have info := data.ready sync.andE₁ (source_le_gap x) hv scales
  have counts := Frame.pair_count ht rows
  exact a.open_measure cut table sh ph sum sync.andE₁ ((budget.impE geom).impE card) gauge
    capacity hj cap hi large hp hl (.eqRefl _) hv hz pi.andE₂ sync.andE₂.andE₂.andE₁
    clock.andE₁ clock.andE₂ card.andE₁ coord counts info.andE₂.andE₂ info.andE₁ info.andE₂.andE₁ main tail

#print axioms open_measure_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
