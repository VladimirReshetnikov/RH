import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitMoments
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenMixedTerms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenIndexSource
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCutoffSource

/-! # The ordinary orbit check with computed trace actions

Use one unpaired list of motions, raw amplitudes and output corrections.
Both scans use the screened amplitudes and the same bounded action labels.
The mixed scan has no pairwise geometric tests. On the diagonal,
one row congruence on a representative per enabled output suffices.
Direct index witnesses on the projected motions are also accepted.
The query supplies the common order and similarity, positivity and
the square discriminant.

The cutoff estimate may use the original sum after cancellation by
groups or by a reweighting of common phase samples. In the latter case,
the adapted motions need only preserve the form and induce the phase
actions. The diagonal estimates and the orbit conclusion still concern
the screened output. -/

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

theorem orbit_from_terms (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (d₀ d' : TraceDiagram 2) (template : Cut 2)
    (indexSource : TraceScreen.IndexSource 1)
    (A₁ A₂ : PairScan.TermTable) (D₁ D₂ : FrameLattices)
    (C E C' E' L P U inv Q motion raw positive residue : PTm 2)
    (G H A N m s v y u x h J z z' B g t₀ extra M₀ Y classes x₁ x₂ : PTm 1)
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
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let cost := pw (fieldPrime σ j) (k*f)
    let v₀ := pw (pw b (num 5)) (k*f)
    let A₀ := pw (q*p) (k*f)*(J₀*s)
    let Z := pw (q*p) f*J₀
    let O := levelTables X
    let f₀ := fullCount σ.leftModulus X
    let prime := fieldPrime σ j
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
    let a := space q d z
    let step := dimensionStep σ j c N s v D J
    let mask := Listing.unlisted Q
    let mask' := Slots.threshold C E C' E'
    let I := PairScan.filter true tag X₀ mask
    let I' := PairScan.filter false tag X₀ mask'
    let μ := Listing.data Z N x
    let ν := Slots.normData q p d (pw q (succ ρ)) (pw p (succ ρ)) f a (space p d z') (pw q f)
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
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      OrbitTests.remainingWith (cutoffSource.checks template motion raw positive U Q
        N B s g t₀ f₀ (pairT Ψ extra) prime O.E O.a O.C G H A m y Z x b (J₀*s))
        C E U F Q G H A N m s v b y K w k q ρ f d z Z x ⟶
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
  intro σ X W₀ j b M W q p f ρ k d D J₀ cost v₀ A₀ Z O f₀ prime Ψ payload₀ l K tag X₀ schedule F cuts w₀ w T a step
    mask mask' I I' μ ν c₁ c₂ d₁ d₂ pairs diagonals sections motions charts t₁ t₂ p₁ p₂ extra₁ extra₂ low high pack e₁ e₂ J₁ J₂ u₁ u₂
    R₁ R₂ R params err diag
  let frames := indexSource.frames I' motion u₂ w₀ q p
  have target := orbit_from_local_costs r t c S d₁ d₂ schedule pairs diagonals frames A₁ A₂ D₁ D₂
    C E C' E' L P U inv Q tag X₀ G H A N m s v y u K x h J z z' B l payload₀ M₀ Y classes x₁ x₂ hN sections
  have places : fullCount σ.leftModulus X = f :=
    congrArg (fun a => fullCount a X) (query_modulus r)
  have ord : [r.supplyGuard t] ⊢[PRAAx] TraceDiagram.orderAt O.E O.a O.C
      (fullCount σ.leftModulus X) O.frame O.rows O.scale (levelUnit X) :=
    level_order_at X (by rw [places]; exact .eqRefl _)
  have norm := field_similarity r t hN (f := fullCount σ.leftModulus X) (by rw [places]; exact .eqRefl _)
  have sq : [r.supplyGuard t] ⊢[PRAAx] TraceDiagram.squareTrace O.E O.C (fullCount σ.leftModulus X) := by
    rw [places]
    exact level_square X
  have clocks := moment_clocks_of_supply r t hN N s v D J (R*classes)
  have par := clocks.andE₂.andE₁
  have hn := le_trans Common.one_le_two clocks.andE₁.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have hm := le_trans (pw_one_le (le_trans Common.one_le_two par.andE₁) _)
    par.andE₂.andE₂.andE₂.andE₁
  have pos : [r.supplyGuard t] ⊢[PRAAx] le one f₀ ⋏ le one (q*p) ⋏ le one prime :=
    .andI par.andE₂.andE₂.andE₁ (.andI hm hn)
  ipra_enter [geom,counts,order,hs,hp,tr₁,tr₂,adj,other,hv,items,indices,cap,coord,prices,mom,
    firstWords,secondWords] with [target,ord,sq,norm,pos]
  have mix := TraceScreen.mixed_of_terms t₁ template motion raw mask positive residue
    N B H s g t₀ f₀ extra μ c₁ k (q*p) prime O.E O.a O.C Ψ x₁ items
  have projected := indexSource.indices d' tag motion raw mask' positive residue
    N B H s l g t₀ f₀ (pairT Ψ extra) ν c₂ k q p prime O.E O.a O.C (pairT Ψ x₂)
    items pos.andE₂.andE₁ indices
  have bounds := TraceScreen.indices_of_projected d' template motion raw mask' positive residue
    N B H s g t₀ f₀ extra ν c₂ k (q*p) prime O.E O.a O.C Ψ x₂ q frames items pos projected
  have same := TraceScreen.diagonal_of_terms d' template motion raw mask' positive residue
    N B H s g t₀ f₀ extra ν c₂ k (q*p) prime O.E O.a O.C Ψ x₂ O.frame O.rows O.scale
    (levelUnit X) q frames items pos ord sq norm bounds
  have basis := (((((target.impE geom).impE counts).impE order).impE hs).impE hp)
  have rest := OrbitTests.remaining_of_cutoff other
    (cutoffSource.cutoff ord norm pos.andE₂.andE₂ items)
  have actions := (((((basis.impE tr₁).impE tr₂).impE adj).impE rest).impE hv)
  have sizes := ((((actions.impE mix).impE same).impE cap).impE coord).impE prices
  have marked := sizes.impE (TraceScreen.label_bound template motion positive N B w₀)
  exact ((marked.impE mom).impE firstWords).impE secondWords

#print axioms orbit_from_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
