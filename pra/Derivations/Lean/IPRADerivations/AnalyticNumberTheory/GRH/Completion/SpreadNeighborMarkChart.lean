import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTurnAtlas

/-! Derive the oriented chart and preservation of all trace forms
from a raw marked split and the label identity. The same pair of
raw programs handles every orientation of each mark. The layout
connects the stored lower forms to the larger split forms. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadNeighborLattice (inverse preserves)
open SpreadNeighborSplitForm (layout)
open SpreadNeighborPadding (supported)
open SpreadNeighborAtlas (live owner label)
open SpreadMatrixTrace (same)
open SpreadNeighborIsometries (Matrices chart vector)
open SpreadNeighborRepresentative (tag)
open SpreadMassNeighbors (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawSplit (B : Program) (U : Matrices) (F G : PTm 2) (E : PTm 1) (s d z y : PTm n) :=
  let u := B.slot d y
  let r := B.reprAt (B.destination d y) z
  let L := inst1 B.params.forms y
  let M := inst1 B.base.size z
  let N := inst1 B.base.size y
  let X := input F d y
  let Y := input G d y
  let H := inst1 E y
  layout B.base.forms L M N (pairT u z) (pairT r z) (pairT u y) (pairT r y) s ⋏
    inverse X Y N ⋏ preserves B.base.forms L N
      (pairT zero (pairT (B.reprAt (owner d) y) y)) (pairT one (pairT u y)) X ⋏
    supported H M ⋏ same (rightMap X (vector U d y) N N one) H N one

variable {A : Program} {seed : PTm 1} {d x i p a s : PTm n}

theorem marked_at (U : Matrices) (F G : PTm 2) (E : PTm 1)
    (f : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x))
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let y := pairT (succ i) x
    let z := pairT i x
    let B := A.sized seed
    let C := (A.descend seed).install
    let K := C.atlas.atlas
    let j := B.destination d y
    let L := inst1 A.params.forms y
    let N := inst1 A.base.size y
    let W := B.orientedMaps U F G E
    (Γ ⊢[PRAAx] inst1 A.labels y ≐ degree p i a) →
    (Γ ⊢[PRAAx] label K d y ≐ tag C.atlas p i a d y) →
    (Γ ⊢[PRAAx] inst1 A.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le (inst1 A.base.size z) N) →
    (Γ ⊢[PRAAx] B.rawSplit U F G E s d z y) →
    (Γ ⊢[PRAAx] chart W K N d y ⋏
      preserves B.forms L N (pairT zero (pairT (owner d) y)) (pairT one (pairT j y))
        (inst2 W.map d y)) := by
  intro y z B C K j L N W labels code e dim raw
  have l := label_quotient (A := C) (x := y) (d := d) (i := i) (f := a) hp labels code
  ipra_obtain ⟨forms,inv,p,m,g⟩ := raw
  have q := slot_turn (F := input F d y) (G := input G d y) (s := s) (E := inst1 E y)
    (V := vector U d y) f ht h e dim forms inv p m g
  exact .andI (chart_read B U K F G E l (previous_at i x) q.andE₁)
    (trace_read B U F G E (previous_at i x) q.andE₂)

#print axioms marked_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
