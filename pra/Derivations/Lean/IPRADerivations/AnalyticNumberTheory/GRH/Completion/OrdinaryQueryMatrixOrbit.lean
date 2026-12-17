import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScreenedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitMatrixList

/-! # The ordinary orbit test on the actual residue matrix list

The supply fixes the two primes, dimension and number of places.
Enumerate all simultaneous invertible matrices. Use the split dual
frame at each modulus and check the proposed list before using it
in either scan. No separate order, transport, adjoint or first-pairing
tests are inputs. Both numerical estimates refer to the guarded list. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 64000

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
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

open LeanProofs.IPRA.Analysis.RationalMatrixFamilies
open LeanProofs.IPRA.Analysis.PairedDiscriminants

open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.FilteredTriples (count out row col)

open LeanProofs.IPRA.Analysis.RationalLatticeBox (FrameLattices)
open OrdinaryTraceOrder (levelMetric level_metric level_square levelTables levelUnit level_order_at)

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (firstFrame secondFrame args total frameData permutation first_frame total_pos)
open Slots (dualRows dualFrame)

theorem orbit_from_matrices (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (d₀ d' : TraceDiagram 2) (template : Cut 2)
    (indexSource : TraceScreen.IndexSource 1)
    (A₁ A₂ : PairScan.TermTable) (D₁ D₂ : FrameLattices)
    (U candidates motion raw positive residue : PTm 2)
    (G H A m s v y listArg h J B g t₀ extra M₀ Y classes x₁ x₂ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (cutoffSource : TraceScreen.CutoffSource 1 := .direct) :
    let σ := r.movingInputs
    let X := cutoffCoordinate
    let W₀ := levelMetric X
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
    let u := args q p d f
    let N := total q p d f
    let inv := permutation true
    let C := firstFrame
    let E := dualFrame C
    let C' := secondFrame
    let E' := dualFrame C'
    let Q := OrbitTests.lineList candidates
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let cost := pw (fieldPrime σ j) (k*f)
    let v₀ := pw (pw b (num 5)) (k*f)
    let A₀ := pw (q*p) (k*f)*(J₀*s)
    let Z := pw (q*p) f*J₀
    let O := levelTables X
    let f₀ := fullCount σ.leftModulus X
    let prime := fieldPrime σ j
    let z := frameData q p d f ρ prime
    let x := OrbitTests.lineData q p d f ρ prime listArg
    let Ψ := levelSimilarity X prime f₀
    let payload₀ := TraceScreen.header s g t₀ f₀ (TraceScreen.tables prime O.E O.C (pairT Ψ extra))
    let l := pairT B (TraceDiagram.termInput prime f₀ payload₀)
    let K := succ B
    let tag := TraceScreen.labels template motion positive
    let X₀ := TraceScreen.screened motion raw
    let schedule := TraceScreen.computed template motion
    let F := byOutput tag X₀
    let cuts := schedule.fixedIndex
    let w₀ := TraceDiagram.termInput (fieldPrime σ j) (fullCount σ.leftModulus X) payload₀
    let w := groupData B s l w₀
    let T := OrbitTests.programs C E U F Q G H A N m s b y K w k q ρ f d z Z x
    let step := dimensionStep σ j c N s v D J
    let mask := Listing.unlisted Q
    let mask' := Slots.threshold C E C' E'
    let I := PairScan.filter true tag X₀ mask
    let I' := PairScan.filter false tag X₀ mask'
    let μ := Listing.data Z N x
    let ν := Slots.normData q p d (pw q (succ ρ)) (pw p (succ ρ)) f (space q d z) (space p d z) (pw q f)
    let c₁ := Rates.mixedData b (k*f) (q*p) (cost*(J₀*s)) (cost*A₀) v₀
    let c₂ := Rates.sameData (pw (pw q f) k) v (cost*(N*(s*s)))
    let d₁ := TraceScreen.diagram d₀ I
    let d₂ := TraceScreen.firstDiagram d' template I' motion positive
    let pairs := TraceScreen.pair I motion (TraceScreen.correction I positive)
    let diagonals := TraceScreen.pair I' motion (TraceScreen.correction I' positive)
    let sections := TraceDiagram.MixedSections.bySearch
    let motions := pairs.motions d₁.g
    let charts := diagonals.motions d₂.g
    let t₁ := (motions.withTests d₁ cuts I).limited cuts I motions.u
    let t₂ := (charts.withTests d₂ cuts I').limited cuts I' charts.u
    let p₁ := (sections.program motions t₁ cuts I).prepared cuts I
    let p₂ := (charts.graphProgram t₂).prepared cuts I'
    let extra₁ := TraceDiagram.storeOrder O.E O.a O.C (pairT Ψ x₁)
    let extra₂ := TraceDiagram.storeOrder O.E O.a O.C (pairT Ψ x₂)
    let low := p₁.output true cuts I
    let high := p₂.output false cuts I'
    let pack := MomentParameters.rowValues k (fullCount σ.leftModulus X) (q*p) (fieldPrime σ j)
    let e₁ := pack extra₁
    let e₂ := pack extra₂
    let J₁ := count I N B (PairScan.payload H s l w₀ μ (pairT c₁ e₁))
    let J₂ := count I' N B (PairScan.payload H s l w₀ ν (pairT c₂ e₂))
    let u₁ := PairScan.parameters N B H s l w₀ μ c₁ e₁
    let u₂ := PairScan.parameters N B H s l w₀ ν c₂ e₂
    let R₁ := A₁.spanSize D₁ I J₁ u₁
    let R₂ := A₂.spanSize D₂ I' J₂ u₂
    let R := maximum R₁ R₂
    let params := momentParameters r t N s v D J (R*classes)
    let err := low.programs PairScan.config (out I) (PairScan.piece I tag) (row I) (col I)
    let diag := high.programs PairScan.config (out I') (PairScan.piece I' tag) (row I') (col I')
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      cutoffSource.checks template motion raw positive U Q
        N B s g t₀ f₀ (pairT Ψ extra) prime O.E O.a O.C G H A m y Z x b (J₀*s) ⟶
      OrbitTests.openDiagonal C E U F Q G H A N m s v b y K w k q ρ f d z Z x ⟶
      le one v ⟶
      TraceScreen.terms motion raw positive residue N B s g t₀ f₀ (pairT Ψ extra) (q*p)
        prime O.E O.a O.C ⟶
      indexSource.checks charts d₂.g mask' residue J₂ u₂ N w₀ ν g t₀ f₀ prime q p ⟶
      le (R*classes*J) (J₀*s) ⟶ le J (pw (k+X*b) (k*f)) ⟶
      params.prices cuts X₀ mask mask' H N B w₀ μ ν ⟶
      S.moments M₀ Y (succ ρ) (pw b (k*f)) cost classes ⟶
      A₁.checks D₁ S true tag X₀ mask err.mixed.label err.mixed.rates.d
        H s N B l w₀ μ (pairT c₁ e₁) M₀ Y W₀ b (succ ρ) f ⟶
      A₂.checks D₂ S false tag X₀ mask' diag.diagonal.label diag.diagonal.rates.d
        H s N B l w₀ ν (pairT c₂ e₂) M₀ Y W₀ b (succ ρ) f ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X W₀ j b M W q p f ρ k d u N inv C E C' E' Q D J₀ cost v₀ A₀ Z O f₀ prime z x Ψ
    payload₀ l K tag X₀ schedule F cuts w₀ w T step
    mask mask' I I' μ ν c₁ c₂ d₁ d₂ pairs diagonals sections motions charts t₁ t₂ p₁ p₂ extra₁ extra₂
    low high pack e₁ e₂ J₁ J₂ u₁ u₂ R₁ R₂ R params err diag
  have fields := fields_of_supply r t hN
  have hq : [r.supplyGuard t] ⊢[PRAAx] le two q := fields.andE₁.andE₁
  have hp : [r.supplyGuard t] ⊢[PRAAx] le two p := fields.andE₂.andE₁
  have hd : [r.supplyGuard t] ⊢[PRAAx] le one d := le_trans (le_add_left _ _) (le_add_left _ _)
  have pos := total_pos d f hq hp
  have laws := first_frame d f ρ prime hq hp
  have act := laws.action
  have dual := laws.dual
  have adj := laws.adjoint
  have zeros := OrbitTests.firstZeros_of_list candidates f prime listArg Z hq hp hd (width_of_supply r t)
  have test := orbit_from_terms r t c S d₀ d' template indexSource A₁ A₂ D₁ D₂
    C E C' E' C (dualRows C) U inv Q motion raw positive residue
    G H A N m s v y u x h J z z B g t₀ extra M₀ Y classes x₁ x₂ hN cutoffSource
  ipra_enter [geom,counts,hs,piv,cut,diagBound] with [test,pos,act,dual,adj,zeros]
  have start := ((((test.impE geom).impE counts).impE pos).impE hs).impE piv
  have rest := ((start.impE act).impE dual).impE adj
  exact rest.impE (.andI zeros (.andI cut diagBound))

#print axioms orbit_from_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
