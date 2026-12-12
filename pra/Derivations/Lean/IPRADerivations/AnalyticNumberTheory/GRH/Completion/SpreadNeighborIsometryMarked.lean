import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometryIndex

/-! At each live mark the split already yields an isometry of
the stored forms. Equality of the two ordinary trace determinants
now gives the magnitude required by the adjugate descent. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborAtlas (owner live)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices chart)
open SpreadNeighborIntegral (integral integer)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isometryTests (T : Tables) (W : Matrices) (S L : PTm 2) (Δ p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (SpreadNeighborAtlas.owner d) y
  let X := inst2 W.map d y
  let s := inst2 S (SpreadNeighborAtlas.owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    (scalarDet (inst2 T.forms zero (pairT one u)) N ≐ scalarDet s N) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral s N ⋏ qmul (SpreadNeighborAdjugate.factor (inst2 L (SpreadNeighborAtlas.owner d) y)) (scalarDet s N) ≐ signed Δ zero

theorem adj_of_isometry_tests (T : Tables) (W : Matrices) (S L : PTm 2)
    (Δ p i f N d y M : PTm n)
    (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero))
    (m : Γ ⊢[PRAAx] lt zero M)
    (a : Γ ⊢[PRAAx] SpreadNeighborLattice.preserves T.forms M N
      (pairT zero (pairT (SpreadNeighborAtlas.owner d) y))
      (pairT one (pairT (inst2 T.complement d y) y)) (inst2 W.map d y))
    (v : Γ ⊢[PRAAx] isometryTests T W S L Δ p i f N d y) :
    Γ ⊢[PRAAx] adjTests T W S L Δ p i f N d y := by
  ipra_obtain ⟨hx,cols,det,s,u,h,c⟩ := v
  refine .andI hx (.andI cols (.andI ?_ (.andI s (.andI u (.andI h c)))))
  refine SpreadNeighborIsometryIndex.at_prime good hx ?_ s c det
  ipra_elim a at zero with [m] using [SpreadMatrixTrace.subst_same,SpreadNeighborTraceForm.subst_pull]

theorem marked_isometry (A : Program) (seed split places Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (i x s d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x)))
    (good : Γ ⊢[PRAAx] neg (rem (inst1 Δ x) (inst1 split (pairT i x)) ≐ zero)) :
    let C := traceData A.base.size split Δ S (adjugateData A.base.size S R)
    let J := A.sourceProgram seed split places F G C
    let B := J.sized seed
    let T := (J.descend seed).install.finalTables
    let W := B.chosenMaps F G E
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let z := pairT i x
    let N := inst1 J.base.size y
    let L := inst1 J.params.forms y
    let f := inst1 places x
    (Γ ⊢[PRAAx] B.frames x) →
    (Γ ⊢[PRAAx] lt (succ i) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] live T.atlas d y) →
    (Γ ⊢[PRAAx] lt zero L) →
    (Γ ⊢[PRAAx] inst1 J.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le (inst1 J.base.size z) N) →
    (Γ ⊢[PRAAx] B.rawSplit T.matrices F G E s d z y) →
    (Γ ⊢[PRAAx] isometryTests T W S R (inst1 Δ x) p i f N d y) →
    (Γ ⊢[PRAAx] adjTests T W S R (inst1 Δ x) p i f N d y) := by
  intro C J B T W p y z N L f h ht hl m a dim raw tests
  let Z := A.withSource seed split places F G C
  have q := marked_at (A := J) (seed := seed) (a := f) (s := s) T.matrices F G E h ht hl hp
    (places_degree split places i x)
    (labeled_at ((Z.withReaders split).chartsFor split) seed split places d i x) a dim raw
  exact adj_of_isometry_tests T W S R _ _ _ _ _ _ _ _ good m q.andE₂ tests

#print axioms marked_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
