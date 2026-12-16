import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutInputs

/-! # Supply both sets of pair rates at the ordinary RH query

Use the frame bound with the coordinate count from the dimension
comparison. Read the rate fields from the two tables of lattice cuts.
The reference table, its two projections and selection
of the pairs are still geometric inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (space transports adjointOn)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadLinkFilling (bessel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open PrimeRemainderAdmissibleRanks (nearRank)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open SpreadBesselScale (sourceRank halfGap)
open SpreadLinkFactors (numerator denominator)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (farCutoff)
open PrimeRemainderPlaceWeights (offWeight)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (byOutput groupData)
open LeanProofs.IPRA.Analysis.PairedDiscriminants (PairRow)

theorem orbit_from_pair_programs (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (low high : PairRow 2)
    (cfg cfg' : PTm 1) (out piece leftRow rightRow out' piece' leftRow' rightRow' : PTm 2)
    (C E C' E' L P U inv Q tag X₀ π back π' back' : PTm 2)
    (G H A N m s v y u K x h J z z' B l w₀ M₀ Y R classes J₁ u₁ V₁ J₂ u₂ V₂ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let σ := r.movingInputs
    let X := cutoffCoordinate
    let j := movingOrder t
    let b := cofinalBase σ X j
    let M := progressionModulus σ.leftModulus σ.twist X
    let W := windowWidth σ X j
    let q := first σ.twist M b W
    let p := second σ.twist M b W
    let f := fullCount (num 18480) X
    let ρ := rank (nearRank X)
    let k := sourceRank X
    let d := k+(two*ρ+one)
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let cost := pw (fieldPrime σ j) (k*f)
    let P₀ := numerator (fieldDiscriminant σ) f (rootScale σ) (piStep σ)
    let Q₀ := denominator (rootScale σ) (piStep σ)
    let β := offWeight X (farCutoff σ X j) b
    let δ := length (fixedPlaces σ X j)
    let v₀ := Frame.divisor P₀ Q₀ b β (halfGap X) δ k f ρ
    let A₀ := Frame.amount D s J (fieldPrime σ j) P₀ Q₀ b k f ρ
    let Z := pw (q*p) f*J₀
    let F := byOutput tag X₀
    let w := groupData B s l w₀
    let T := OrbitTests.programs C E U F Q G H A N m s b y K w k q ρ f d z Z x
    let a := space q d z
    let step := dimensionStep σ j c N s v D J
    let err := low.programs cfg out piece leftRow rightRow
    let diag := high.programs cfg' out' piece' leftRow' rightRow'
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      OrbitTests.remaining C E U F Q G H A N m s v b y K w k q ρ f d z Z x (J₀*s) ⟶
      le one v ⟶ le J (pw (k+X*b) (k*f)) ⟶
      inst1 cfg u₁ ≐ Rates.mixedData b (k*f) (q*p) (cost*(J₀*s)) (cost*A₀) v₀ ⟶
      inst1 cfg' u₂ ≐ Rates.sameData (pw (pw q f) k) v (cost*(N*(s*s))) ⟶
      low.mixedTable J₁ u₁ ⟶ high.sameTable J₂ u₂ (pw q f) ⟶
      OrbitTests.projectionData S err.mixed diag.diagonal π back π' back' tag X₀ C E C' E' Q
        H N s b K k q p ρ f d z z' Z x B l w₀ M₀ Y R classes cost J₁ u₁ V₁ J₂ u₂ V₂ ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ k d D J₀ cost P₀ Q₀ β δ v₀ A₀ Z F w T a step err diag
  have frame := frame_bound_of_supply r t hN D s J
  dsimp only at frame
  have places : fullCount σ.leftModulus X = f :=
    congrArg (fun a => fullCount a X) (query_modulus r)
  rw [places] at frame
  have guards := SpreadLinkFilling.guards _ _ _ _ _ _ _ (clocks_of_supply r t hN).andE₁.andE₁
  have hb : [r.supplyGuard t] ⊢[PRAAx] le one b := le_trans (by ipra_le!) guards.andE₁
  have test := orbit_from_projections r t c S err.mixed diag.diagonal
    C E C' E' L P U inv Q tag X₀ π back π' back' G H A N m s v y u K x h J z z'
    B l w₀ M₀ Y R classes J₁ u₁ V₁ J₂ u₂ V₂ hN
  ipra_enter [geom,counts,order,hs,hp,left,right,adj,other,hv,coord,lc,hc,lo,hi,raw]
    with [test,hb,frame]
  have start := (((test.impE geom).impE counts).impE order).impE hs
  have last := ((((start.impE hp).impE left).impE right).impE adj).impE other
  exact last.impE (.andI (err.mixed_rows hb (frame.impE coord) (low.mixed_inputs lc lo))
    (.andI (diag.diagonal_rows hv (high.same_inputs hc hi)) raw))

#print axioms orbit_from_pair_programs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
