import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPrimeDescent

/-! Use the absolute determinant of the marked forward map
in place of any denominator tests on the inverse. The inverse
identity is supplied by the marked split and the basis need
not have a fixed orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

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
open SpreadNeighborDiscriminantDual (dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def detTests (T : Tables) (W : Matrices) (S A : PTm 2) (Δ p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (owner d) y
  let X := inst2 W.map d y
  let s := inst2 S (owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    SpreadNeighborCramerClearing.magnitude X N (pw p N) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    dual (inst2 A (owner d) y) s Δ N

theorem coarse_of_determinant (T : Tables) (W : Matrices) (S A : PTm 2) (Δ p i f N d y : PTm n)
    (c : Γ ⊢[PRAAx] chart W T.atlas N d y)
    (v : Γ ⊢[PRAAx] detTests T W S A Δ p i f N d y) :
    Γ ⊢[PRAAx] coarseTests T W S A Δ p i f N d y := by
  ipra_obtain ⟨hx,cols,g,s,u,a⟩ := v
  exact .andI hx (.andI cols (.andI (SpreadNeighborCramerClearing.inverse hx
    (SpreadNeighborRepresentative.chart_inverse c).andE₂ g) (.andI s (.andI u a))))

theorem marked_determinant (A : Program) (seed split places Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (i x s d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let C := traceData A.base.size split Δ S R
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
    (Γ ⊢[PRAAx] inst1 J.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le (inst1 J.base.size z) N) →
    (Γ ⊢[PRAAx] B.rawSplit T.matrices F G E s d z y) →
    (Γ ⊢[PRAAx] detTests T W S R (inst1 Δ x) p i f N d y) →
    (Γ ⊢[PRAAx] coarseTests T W S R (inst1 Δ x) p i f N d y) := by
  intro C J B T W p y z N L f h ht hl a dim raw tests
  let Z := A.withSource seed split places F G C
  have q := marked_at (A := J) (seed := seed) (a := f) (s := s) T.matrices F G E h ht hl hp
    (places_degree split places i x)
    (labeled_at ((Z.withReaders split).chartsFor split) seed split places d i x) a dim raw
  exact coarse_of_determinant _ _ _ _ _ _ _ _ _ _ _ q.andE₁ tests

#print axioms marked_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
