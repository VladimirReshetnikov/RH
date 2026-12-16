import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairPrograms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitFrameLists
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanConfig
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBase


/-! # Compute the two pair tables at the ordinary query

The two masks fix the retained pairs. Compute both table lengths, the
inputs for the rate programs, the four indices of each pair and the
decoders for both projections. For each nonzero term, check its target
row class and its lift at the residue specified by the output and that
class. The block diagonal metric makes distinct classes orthogonal.
A retained pair has positive pairing, hence two nonzero terms in a
common class, with the same reduction and computed mark. Each lattice count in the frame tests
is a count of individual terms, bounded by recovering short
columns in a common integral form and differences in three lattices.
Within a lift class both frames move to the same selected representative
under explicit level transformations fixing the reference frame.
The complement comparison recovers one integral matrix multiplying
the scalar across all the projected difference columns. The first four
labels then select a second representative for the complement. Together
with the products, this determines the middle and lower blocks. The fifth
label selects a common origin. The shared columns or the full-rank
projection then control the difference of the upper blocks. Unital extension
maps recover the restricted columns. A common Gram matrix for these
extensions gives the equality of forms used by the last residue to
match all three blocks by a central level transformation. The products
of three moves and two moves send the original frames to equal images.
The common scalar action comes from a coordinate retraction and trace
coefficients. Each representative transports that action through its
matrix. Stability of the middle projection gives the restricted action.
The two normalization moves and the central correction preserve
scalars by the row equations, for every choice of partner and anchors.
Each list uses a fixed form code and scalar action code. The first term
witnesses that the list is nonempty, so the common mark lies below the
modular stabilizer count. For the cost tests we use the least positive
bound on the marks of both retained tables. On exact frame collisions the common mark forces equal matrix
residues, giving the two residue searches and a common decoded reduction.
The two-sided factorization gives a marked integral isomorphism
between the source lattices. Each retained term uses one lift program in
both positions. The class and term minima first identify the source
classes and then the two term indices. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 15500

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
open LeanProofs.IPRA.Analysis.PairedDiscriminants (PairRow)

open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.FilteredTriples (count out row col)

open LeanProofs.IPRA.Analysis.RationalLatticeBox (FrameLattices)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integerMatrix)

theorem orbit_from_frame_lists (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (low high : PairRow 2)
    (A₁ A₂ : PairScan.TermTable) (D₁ D₂ : FrameLattices) (W₀ : PTm 1)
    (C E C' E' L P U inv Q tag X₀ : PTm 2)
    (G H A N m s v y u K x h J z z' B l w₀ M₀ Y classes e₁ e₂ : PTm 1)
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
    let v₀ := pw (pw b (num 5)) (k*f)
    let A₀ := pw (q*p) (k*f)*(J₀*s)
    let Z := pw (q*p) f*J₀
    let F := byOutput tag X₀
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
    let J₁ := count I N B (PairScan.payload H s l w₀ μ (pairT c₁ e₁))
    let J₂ := count I' N B (PairScan.payload H s l w₀ ν (pairT c₂ e₂))
    let u₁ := PairScan.parameters N B H s l w₀ μ c₁ e₁
    let u₂ := PairScan.parameters N B H s l w₀ ν c₂ e₂
    let R₁ := A₁.spanSize D₁ I J₁ u₁
    let R₂ := A₂.spanSize D₂ I' J₂ u₂
    let R := maximum R₁ R₂
    let err := low.programs PairScan.config (out I) (PairScan.piece I tag) (row I) (col I)
    let diag := high.programs PairScan.config (out I') (PairScan.piece I' tag) (row I') (col I')
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      OrbitTests.remaining C E U F Q G H A N m s v b y K w k q ρ f d z Z x (J₀*s) ⟶
      le one v ⟶
      low.mixedTable J₁ u₁ ⟶ high.sameTable J₂ u₂ (pw q f) ⟶
      low.mixedFlags J₁ u₁ (q*p) ⟶
      low.sized X₀ (out I) (row I) (col I) H s J₁ u₁ w₀ (R*classes) b cost (J₀*s) N v k f ⟶
      high.sized X₀ (out I') (row I') (col I') H s J₂ u₂ w₀ (R*classes) b cost (J₀*s) N v k f ⟶
      allLabels tag N B K l ⟶ S.moments M₀ Y (succ ρ) (pw b (k*f)) cost classes ⟶
      symmetric W₀ (two*f) ⟶ positivePivots W₀ (two*f) ⟶ integerMatrix W₀ (two*f) ⟶
      A₁.checks D₁ S true tag X₀ mask err.mixed.label err.mixed.rates.d
        H s N B l w₀ μ (pairT c₁ e₁) M₀ Y W₀ b (succ ρ) f ⟶
      A₂.checks D₂ S false tag X₀ mask' diag.diagonal.label diag.diagonal.rates.d
        H s N B l w₀ ν (pairT c₂ e₂) M₀ Y W₀ b (succ ρ) f ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ k d D J₀ cost v₀ A₀ Z F w T a step
    mask mask' I I' μ ν c₁ c₂ J₁ J₂ u₁ u₂ R₁ R₂ R err diag
  let left := (A₁.program D₁ I).list D₁
  let right := (A₂.program D₂ I').list D₂
  have target := orbit_from_pair_programs r t c S low high PairScan.config PairScan.config
    (out I) (PairScan.piece I tag) (row I) (col I) (out I') (PairScan.piece I' tag) (row I') (col I')
    C E C' E' L P U inv Q tag X₀ left.project (left.pairCode I).decoder right.project (right.pairCode I').decoder
    G H A N m s v y u K x h J z z' B l w₀ M₀ Y R classes J₁ u₁ (pairT J₁ u₁) J₂ u₂ (pairT J₂ u₂) hN
  have base := frame_base_of_supply r t hN
  ipra_enter [geom,counts,order,hs,hp,tr₁,tr₂,adj,other,hv,lo,hi,flags,ls,ds,labels,mom,
    sw,pw₀,iw,firstWords,secondWords] with [target,base]
  ipra_rcases base as ⟨hb,hf,fp,rb⟩
  have oneRow := PairScan.frame_tests_of_words sw pw₀ iw hb hf (Common.one_le_succ _) fp rb
    (PairScan.TermTable.realized_of_checks firstWords (maximum_left R₁ R₂))
  have twoRow := PairScan.frame_tests_of_words sw pw₀ iw hb hf (Common.one_le_succ _) fp rb
    (PairScan.TermTable.realized_of_checks secondWords (maximum_right R₁ R₂))
  have start := (((target.impE geom).impE counts).impE order).impE hs
  have orbit := (((((start.impE hp).impE tr₁).impE tr₂).impE adj).impE other).impE hv
  have rate := (orbit.impE (PairScan.config_at N B H s l w₀ μ c₁ e₁)).impE
    (PairScan.config_at N B H s l w₀ ν c₂ e₂)
  refine (((((rate.impE lo).impE hi).impE flags).impE ls).impE ds).impE ?_
  exact (((((OrbitTests.frame_locations S err.mixed diag.diagonal left right zero zero
    tag X₀ C E C' E' Q H N s b K k q p ρ f d z z' Z x B l w₀ M₀ Y R classes cost
    (pairT c₁ e₁) (pairT c₂ e₂)).impE
      (le_trans (A₁.positive_size D₁ I J₁ u₁) (maximum_left R₁ R₂))).impE labels).impE mom).impE oneRow).impE twoRow

#print axioms orbit_from_frame_lists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
