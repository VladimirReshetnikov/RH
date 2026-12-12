import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceAtlas

/-! Install the source lift and signed parts programs. On each
live mark the raw split supplies the required inverse and trace
identities after turning by the selected lower isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadNeighborAtlas (owner live)
open SpreadNeighborPartMatrix (parts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withSource (A : Program) (seed split places : PTm 1) (F G : PTm 2) (C : SourceMatrices) :=
  let J := ((A.withReaders split).chartsFor split).labeled seed split places
  let B := J.sized seed
  {A with base := {A.base with
    parts := partProgram A.base.size split (B.inverseProgram G)
    lifts := sourceLift A.base.size (B.mapProgram F) C.left}}

def sourceProgram (A : Program) (seed split places : PTm 1) (F G : PTm 2) (C : SourceMatrices) :=
  let Z := A.withSource seed split places F G C
  ((Z.withReaders split).chartsFor split).labeled seed split places

theorem source_map (A : Program) (seed split places : PTm 1)
    (F G : PTm 2) (C : SourceMatrices) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let P := A.sourceProgram seed split places F G C
    (J.sized seed).mapProgram F = (P.sized seed).mapProgram F := by
  intros
  rfl

theorem source_inverse (A : Program) (seed split places : PTm 1)
    (F G : PTm 2) (C : SourceMatrices) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let P := A.sourceProgram seed split places F G C
    (J.sized seed).inverseProgram G = (P.sized seed).inverseProgram G := by
  intros
  rfl

theorem marked_source (A : Program) (seed split places : PTm 1)
    (F G : PTm 2) (C : SourceMatrices) (E : PTm 1) (i x s d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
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
    (Γ ⊢[PRAAx] sourceTests T W C p i f N d y) →
    (Γ ⊢[PRAAx] lineTests T W p i f N d y) := by
  intro J B T W p y z N L f h ht hl m a dim raw tests
  let Z := A.withSource seed split places F G C
  let K := ((A.withReaders split).chartsFor split).labeled seed split places
  have q := marked_at (A := J) (seed := seed) (a := f) (s := s) T.matrices F G E h ht hl hp
    (places_degree split places i x)
    (labeled_at ((Z.withReaders split).chartsFor split) seed split places d i x) a dim raw
  have r : T.parts = partProgram A.base.size split ((K.sized seed).inverseProgram G) := rfl
  have l : T.lifts = sourceLift A.base.size ((K.sized seed).mapProgram F) C.left := rfl
  rw [source_inverse A seed split places F G C] at r
  rw [source_map A seed split places F G C] at l
  refine lines_of_source A.base.change split T W C i x f L N d rfl hp m
    (integral_shape A.base.basis split A.base.size i x (inst2 T.complement d y)) ?_ ?_
    q.andE₁ q.andE₂ tests
  · rw [l]
    exact source_lift_read A.base.size W.map C.left d y
  · rw [r]
    exact part_read A.base.size split W.inverse i x d

#print axioms marked_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
