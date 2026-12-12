import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMarkChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescendingCharts

/-! Install the computed matrices in the descending table. A live
record now needs its raw split, its reverse tag and the finite
modular tests on the computed image. The chart and the trace
identities used by the mass comparison follow internally. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborLattice (preserves)
open SpreadNeighborAtlas (live owner label)
open SpreadNeighborIsometries (Matrices chart)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborRepresentative (tag)
open SpreadMassNeighbors (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withMaps (A : Program) (W : Matrices) : Program :=
  {A with base := {A.base with matrices := W}}

def installTurns (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) : Program :=
  A.withMaps ((A.sized seed).orientedMaps A.base.matrices F G E)

def chosenMaps (B : Program) (F G : PTm 2) (E : PTm 1) :=
  B.orientedMaps B.connect.install.finalTables.matrices F G E

def modular (T : Tables) (W : Matrices) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  SpreadNeighborFiniteChart.chart T.basis T.change T.first T.second p i f N (pairT d y) u
    (inst2 W.map d y) (inst2 W.inverse d y) (inst2 T.lifts d y) (inst2 T.parts d y)

theorem sized_maps (A : Program) (seed : PTm 1) (W : Matrices) :
    (A.withMaps W).sized seed = (A.sized seed).withMaps W := rfl

theorem connect_maps (A : Program) (W : Matrices) :
    (A.withMaps W).connect = A.connect.withMaps W := rfl

theorem install_maps (A : Program) (W : Matrices) :
    (A.withMaps W).install = A.install.withMaps W := rfl

theorem final_maps (A : Program) (W : Matrices) :
    (A.withMaps W).finalTables =
      {A.finalTables with matrices := {A.finalTables.matrices with
        map := W.map, inverse := W.inverse, reference := W.reference, distinguished := W.distinguished}} :=
  rfl

theorem installed (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) :
    ((A.installTurns seed F G E).descend seed).install.finalTables =
      {(A.descend seed).install.finalTables with matrices := (A.sized seed).chosenMaps F G E} := by
  unfold installTurns descend
  rw [sized_maps,connect_maps,install_maps,final_maps]
  rfl

theorem include_turn (T : Tables) (W : Matrices) (p i f L N d y : PTm n)
    (code : Γ ⊢[PRAAx] label T.atlas d y ≐ tag (family T) p i f d y)
    (eqs : Γ ⊢[PRAAx] chart W T.atlas N d y ⋏
      preserves T.forms L N (pairT zero (pairT (owner d) y))
        (pairT one (pairT (inst2 T.complement d y) y)) (inst2 W.map d y))
    (tests : Γ ⊢[PRAAx] modular T W p i f N d y) :
    Γ ⊢[PRAAx] mapAt {T with matrices := W} p i f L N d y :=
  .andI code (.andI eqs.andE₁ (.andI eqs.andE₂ tests))

variable {A : Program} {seed : PTm 1} {d x i p a s : PTm n}

theorem map_of_split (F G : PTm 2) (E : PTm 1)
    (f : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x))
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let y := pairT (succ i) x
    let z := pairT i x
    let B := A.sized seed
    let T := (A.descend seed).install.finalTables
    let L := inst1 A.params.forms y
    let N := inst1 A.base.size y
    (Γ ⊢[PRAAx] inst1 A.labels y ≐ degree p i a) →
    (Γ ⊢[PRAAx] inst1 A.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le (inst1 A.base.size z) N) →
    (Γ ⊢[PRAAx] label T.atlas d y ≐ tag (family T) p i a d y) →
    (Γ ⊢[PRAAx] B.rawSplit T.matrices F G E s d z y) →
    (Γ ⊢[PRAAx] modular T (B.chosenMaps F G E) p i a N d y) →
    (Γ ⊢[PRAAx] mapAt ((A.installTurns seed F G E).descend seed).install.finalTables
      p i a L N d y) := by
  intro y z B T L N labels e dim code raw tests
  rw [installed]
  have q := marked_at (a := a) (s := s) T.matrices F G E f ht h hp labels code e dim raw
  exact include_turn T (B.chosenMaps F G E) p i a L N d y code q tests

#print axioms map_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
