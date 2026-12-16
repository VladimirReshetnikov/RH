import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentSpace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOpenMeasure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMinorMixture
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentSplit

/-! # A single local estimate at the ordinary query

Compare the two discriminants inside iPRA. Only the winning branch
needs its matrix bounds. The geometry, coordinate counts and test
matrix are shared, and both conclusions use the pair program rates. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 22000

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
open PairedDiscriminants (PairRow Cut MinorSamples)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open FinalLevelPiBracket (piNum piDen)
open SpreadLinkFilling (bessel)

theorem pair_size_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (row : PairRow 1) (cut : Cut 1) (scale den count : PTm 2) (g : MinorSamples 1)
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
    let I := bessel q p k f ρ B*m
    let openCell := matEq (matAdd A E m m) Z m m ⋏
      le cut.term (pw b (num 270*pw (succ ρ) two*f)) ⋏ le one cut.index ⋏
      le (ap2 (prodF count) f y) C ⋏ data.scales f y ⋏
      a.principal cut H m A (succ ρ)
        (ap2 (prodF table.top) f y*table.measureNum y N k f ρ v Q)
        (ap2 (prodF table.bottom) f y*table.measureDen y (q*p) k f ρ z P) ⋏
      a.error H m E b
    let minor := le one cut.minor ⋏ le one cut.rank ⋏ g.estimates cut H Z m (q*p) b k f C
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶
      symmetric H m ⟶ positivePivots H m ⟶ le cut.rank ρ ⟶
      le one (T*d) ⟶ le one L ⟶ le T (bessel q p k f ρ B) ⟶ le (d*C) m ⟶
      le C (pw (k+x*b) (k*f)) ⟶
      (lt (pw N f*cut.minor) cut.term ⟶ openCell) ⟶
      (le cut.term (pw N f*cut.minor) ⟶ minor) ⟶
      a.pairSize cut H Z m (T*d) b (pw N (k*f)) I R L := by
  intro s x j f b w u M width q p ρ k P Q N z v data table y step a I openCell minor
  have top := open_measure_of_supply r t c hN row cut scale den count R m L B C T d H A E Z
  have low := minor_mixture_of_supply r t hN row cut g.samples g.maps g.forward g.reverse
    g.first g.second g.majorant g.reverseMajorant T d C m H g.left g.right Z g.terms g.weights
    g.action g.height g.width g.source g.target g.den g.bound g.clearing g.coeff g.index
    g.reverseIndex g.forwardData g.reverseData
  have cap := moment_space_of_supply r t c hN R m L B C
  have price := frame_bound_of_supply r t hN B m C
  have par := gauge_parameters_of_supply r t hN
  have hb := le_trans Common.one_le_two par.andE₁
  have hm := le_trans (pw_le_pw_exp hb (by ipra_le! : [r.supplyGuard t] ⊢[PRAAx] le (num 5) (num 19)))
    par.andE₂.andE₂.andE₂.andE₁
  ipra_enter [geom,card,sh,ph,hj,hp,hl,ht,rows,coord,big,small] with [top,low,cap,price,hb,hm]
  have countBound := Frame.pair_count ht rows
  have space := (cap.impE geom).impE card
  refine a.pair_size cut hb hm hl countBound space (price.impE coord).andE₂ ?_ ?_
  · have start := (((top.impE geom).impE card).impE sh).impE ph
    ipra_enter [large] with [start,hj,hp,hl,ht,rows,big]
    have h := big.impE large
    unfold openCell at h
    ipra_rcases h as ⟨sum,bound,hi,cost,scales,main,tail⟩
    have step₁ := ((((start.impE sum).impE hj).impE bound).impE hi).impE large
    have step₂ := ((((step₁.impE hp).impE hl).impE ht).impE rows).impE cost
    exact ((step₂.impE scales).impE main).impE tail
  · have start := ((low.impE coord).impE sh).impE ph
    ipra_enter [short] with [start,hp,small]
    have h := small.impE short
    unfold minor MinorSamples.estimates at h
    ipra_rcases h as ⟨hx,hr,left,right,pos,he,iso,weights,eq,index,budget,fwd,rev⟩
    have step₁ := ((((start.impE left).impE right).impE pos).impE he).impE iso
    have step₂ := ((((step₁.impE weights).impE eq).impE hp).impE hx).impE hr
    exact ((((step₂.impE short).impE index).impE budget).impE fwd).impE rev

#print axioms pair_size_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
