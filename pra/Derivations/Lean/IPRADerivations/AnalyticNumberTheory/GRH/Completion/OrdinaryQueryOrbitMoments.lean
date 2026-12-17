import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySimilarity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceDiscriminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMixedSections
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRankTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameLists

/-! # Verify the ordinary orbit tests from local matrix estimates

Use the common dimension comparison once, then shift its consequences
to each retained row. Check the norm of each nonzero term
once over the union of both masks. Both trace diagrams start from
the original lift matrices. The selected terms determine the integral
cuts, and the diagonal index can be checked before the basis changes.
Both lists use the same trace order and metric at the ordinary conductor.
Each lift uses the exact square root of the trace discriminant raised
to the number of blocks. Both scans recover the same algebra tables.
The two selected indices supply the common clearing product.
For each pair a common change of coordinates transports the two
frame matrices. Extending the positive block by the computed negative correction
fixes the columns required in the product calculation. The two basis
changes have the same residue. The first represents this residue in
both frame equations and the increments are computed by division.
Each source matrix determines the isotropic pair and the product matrix.
The two isotropic blocks themselves generate the frame lattice, with
identity coordinates. Product nonvanishing forces full column rank,
hence the cleared coordinate index is exactly N^h. Each transition
still uses the opposite frame index. Both scans and the individual
term estimates read the fixed index from the shared input.
Both scans project to the first hyperbolic coordinate and the negative
row. Both vanish on the standard columns. The projected image rank sets the
generator count on each side and must fit that side's cell rank allowance.
The two sections give a common representative in either direction.
The two standard displacements prove that the quotient maps the restricted
kernel into the opposite frame span. This computes both transitions.
The program reads the scaled negative coordinate on both exchanged
matrices. The graph equation gives the test comparison on the initial
kernel and the transport fixes the cleared negative row. The lift
recovers the image, Gram and projection corrections by restricting to
the further kernel of those forms. Both negative rows vanish there.
On the original negative kernel the two lifts keep the unchanged positive
coordinates and the negative of the last plane input. The similarity gives
the retained metric and a field-linear inverse on the positive block.
An integral section puts those coordinates back in the original lattice.
Both transitions use this section. Each lift adjoins the computed
generator coordinates. The two rank bounds on the standard images
now give the level equations. The last columns return to the original
ambient space for the mixed comparison.
A full product supplies the minor and, with the trace adjoint, the term.
In a selected mixed scan each side can instead use two shared tails
and a shared final block. In that case its term is zero and its
minor comes from the leading block. The cut rank fixes the split.
In the rank-based scan both sections are computed from the cut
ranks. A rank at most the number of hyperbolic pairs uses the shared
columns, and a higher rank uses the full product. The search mode
checks the stored ranks against the first dependent prefixes and
computes the minor sizes. In the shared case one scalar character
test per position supplies the flag comparisons. The sign variant
instead checks cancellation on the two individual matrices, which
the pair filter proves are nonzero. Neither case needs a separate
determinant nonvanishing test. Equal actions
must have at least one zero term, automatic for a shared cell.
The positive rank and number of hyperbolic pairs
determine the ambient dimension. A distinguished integral plane
supplies the metric on the last positive coordinate and the negative
line. The two-square representation of the selected prime
and the imaginary unit supply the four coordinate maps for both motions.
The selected section supplies both the volume estimate and the
field-linear graph action on the original rows. The diagonal scan
continues to use trace-weighted sections.
The chart computes the lifts, transition and pairing corrections. On the diagonal
the two motions present the same action and compute the lifts
with zero padding of the test rows. Both scans limit each first
block to the rank allowance before forming the lift.
The reference moments supply positivity of the class count and the
computed ranges supply positivity of the mark count for empty masks too. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 23000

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
open LeanProofs.IPRA.Analysis.PairedDiscriminants (PairRow Cut MomentParameters TraceDiagram)

open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.FilteredTriples (count out row col)

open LeanProofs.IPRA.Analysis.RationalLatticeBox (FrameLattices)
open OrdinaryTraceOrder (levelMetric level_metric level_square levelTables levelUnit level_order_at)

theorem orbit_from_local_costs (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (d₁ d₂ : TraceDiagram 2) (schedule : Cut 2)
    (pairs : TraceDiagram.LatticePair 2)
    (diagonals : TraceDiagram.LatticePair 2) (frames : TraceDiagram.DiagonalAttachments 2)
    (A₁ A₂ : PairScan.TermTable) (D₁ D₂ : FrameLattices)
    (C E C' E' L P U inv Q tag X₀ : PTm 2)
    (G H A N m s v y u K x h J z z' B l payload₀ M₀ Y classes x₁ x₂ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (sections : TraceDiagram.MixedSections := .weighted) :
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
    let O := levelTables X
    let motions := pairs.motions d₁.g
    let charts := diagonals.motions d₂.g
    let t₁ := (motions.withTests d₁ cuts I).limited cuts I motions.u
    let t₂ := (charts.withTests d₂ cuts I').limited cuts I' charts.u
    let p₁ := (sections.program motions t₁ cuts I).prepared cuts I
    let p₂ := (charts.graphProgram t₂).prepared cuts I'
    let Ψ := levelSimilarity X (fieldPrime σ j) (fullCount σ.leftModulus X)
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
      OrbitTests.remaining C E U F Q G H A N m s v b y K w k q ρ f d z Z x (J₀*s) ⟶
      le one v ⟶
      sections.rows pairs t₁ cuts I X₀ J₁ u₁ w₀ s O.frame O.rows O.scale (levelUnit X) ⟶
      charts.sameRows diagonals.positive t₂ cuts I' J₂ u₂ q O.frame O.rows O.scale (levelUnit X) frames ⟶
      le (R*classes*J) (J₀*s) ⟶ le J (pw (k+X*b) (k*f)) ⟶
      params.prices cuts X₀ mask mask' H N B w₀ μ ν ⟶
      allLabels tag N B K l ⟶ S.moments M₀ Y (succ ρ) (pw b (k*f)) cost classes ⟶
      A₁.checks D₁ S true tag X₀ mask err.mixed.label err.mixed.rates.d
        H s N B l w₀ μ (pairT c₁ e₁) M₀ Y W₀ b (succ ρ) f ⟶
      A₂.checks D₂ S false tag X₀ mask' diag.diagonal.label diag.diagonal.rates.d
        H s N B l w₀ ν (pairT c₂ e₂) M₀ Y W₀ b (succ ρ) f ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X W₀ j b M W q p f ρ k d D J₀ cost v₀ A₀ Z F cuts w₀ w T a step
    mask mask' I I' μ ν c₁ c₂ O motions charts t₁ t₂ p₁ p₂ Ψ extra₁ extra₂ low high pack e₁ e₂ J₁ J₂ u₁ u₂
    R₁ R₂ R params err diag
  have target := orbit_from_frame_lists r t c S low high A₁ A₂ D₁ D₂ W₀ C E C' E' L P U inv Q
    tag X₀ G H A N m s v y u K x h J z z' B l w₀ M₀ Y classes e₁ e₂ hN
  have bound := moment_ready_of_supply r t c hN N s v D J (R*classes) H
  have places : fullCount σ.leftModulus X = f :=
    congrArg (fun a => fullCount a X) (query_modulus r)
  have ord : [r.supplyGuard t] ⊢[PRAAx] TraceDiagram.orderAt O.E O.a O.C
      (fullCount σ.leftModulus X) O.frame O.rows O.scale (levelUnit X) :=
    level_order_at X (by rw [places]; exact .eqRefl _)
  have norm := field_similarity r t hN (f := fullCount σ.leftModulus X) (by rw [places]; exact .eqRefl _)
  have sq : [r.supplyGuard t] ⊢[PRAAx] TraceDiagram.squareTrace O.E O.C (fullCount σ.leftModulus X) := by
    rw [places]
    exact level_square X
  ipra_enter [geom,counts,order,hs,hp,tr₁,tr₂,adj,other,hv,mix,same,cap,coord,prices,labels,mom,
    firstWords,secondWords] with [target,bound,ord,sq,norm]
  have pos := Common.one_le_mul R classes
    (le_trans (A₁.positive_size D₁ I J₁ u₁) (maximum_left R₁ R₂)) mom.andE₁
  have arithmetic := (((((bound.impE geom).impE counts).impE hs).impE hp).impE pos).impE hv
  have ready := (arithmetic.impE (by
    change _ ⊢[PRAAx] le (R*classes*J) (bessel q p k (fullCount σ.leftModulus X) ρ D*s)
    rw [places]
    exact cap)).impE (by
      change _ ⊢[PRAAx] le J (pw (k+X*b) (k*fullCount σ.leftModulus X))
      rw [places]
      exact coord)
  have positive := (p₁.build true cuts I).positive_row cuts I J₁ N B l w₀ μ c₁ extra₁ ready
  have ranked := sections.ranked pairs d₁ cuts I X₀ J₁ u₁ w₀ s O.frame O.rows O.scale (levelUnit X) positive
    ((sections.program motions t₁ cuts I).stored_orders true cuts I J₁ N B H s l w₀ μ c₁ k (q*p) (fieldPrime σ j)
      (pairT Ψ x₁) ord sq)
    ((sections.program motions t₁ cuts I).stored_similarities true cuts I J₁ N B H s l w₀ μ c₁ k (q*p) x₁ norm)
    (p₁.fixed_indices true schedule I J₁ N B H s l payload₀ μ c₁ k (fullCount σ.leftModulus X)
      (q*p) (fieldPrime σ j) extra₁)
    (PairScan.nonzero_rows true tag X₀ mask N B H s l w₀ μ (pairT c₁ e₁)) mix
  have positive' := (p₂.build false cuts I').positive_row cuts I' J₂ N B l w₀ ν c₂ extra₂ ready
  have diagonal := diagonals.diagonal d₂ cuts I' J₂ u₂ q O.frame O.rows O.scale (levelUnit X) frames
    positive' ((charts.graphProgram t₂).stored_orders false cuts I' J₂ N B H s l w₀ ν c₂ k (q*p)
      (fieldPrime σ j) (pairT Ψ x₂) ord sq)
    ((charts.graphProgram t₂).stored_similarities false cuts I' J₂ N B H s l w₀ ν c₂ k (q*p) x₂ norm)
    (p₂.fixed_indices false schedule I' J₂ N B H s l payload₀ ν c₂ k (fullCount σ.leftModulus X)
      (q*p) (fieldPrime σ j) extra₂) same
  have hi := (p₂.build false cuts I').same_table cuts I' J₂ N B l w₀ ν c₂ extra₂ q _ ready diagonal
  change _ ⊢[PRAAx] high.sameTable J₂ u₂ (pw q params.f) at hi
  rw [show params.f = f from places] at hi
  have lo := PairRow.mixed_of_ranked ranked
  have guards := params.rank_guard cuts I low J₁ N B H l w₀ μ c₁ extra₁ ranked
  have leftMatch := params.scan_mixed cuts I low J₁ N B H l w₀ μ c₁ extra₁ guards
  have ls := MomentParameters.mixed_sizes ready (MomentParameters.table_of_matches
    (mix := true) (tag := tag) (z := l) (x := pairT c₁ e₁) prices leftMatch)
  have ds := MomentParameters.diagonal_sizes ready (MomentParameters.table_of_matches
    (mix := false) (tag := tag) (z := l) (x := pairT c₂ e₂) prices
    (params.scan_diagonal cuts I' high J₂ N B H l w₀ ν c₂ extra₂))
  have start := (((target.impE geom).impE counts).impE order).impE hs
  have orbit := (((((start.impE hp).impE tr₁).impE tr₂).impE adj).impE other).impE hv
  have rates := (orbit.impE lo).impE hi
  ipra_obtain ⟨sw,pw₀,iw⟩ := level_metric X
  refine ((((((((rates.impE ?_).impE ?_).impE labels).impE mom).impE sw).impE pw₀).impE iw).impE
    firstWords).impE secondWords
  · unfold MomentParameters.identityAmount MomentParameters.cost at ls
    rw [show (momentParameters r t N s v D J (R*classes)).f = f from places] at ls
    exact ls
  · unfold MomentParameters.cost at ds
    rw [show (momentParameters r t N s v D J (R*classes)).f = f from places] at ds
    exact ds

#print axioms orbit_from_local_costs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
