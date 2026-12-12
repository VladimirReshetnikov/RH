import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTurnChart

/-! Orient the raw split in a descending slot. Both matrices are
computed from a single raw isometry for the mark. The reference
basis uses that split and the representative isometry, before
the choice of orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborLattice (inverse preserves)
open SpreadNeighborSplitForm (layout)
open SpreadNeighborPadding (pad subst_pad supported carry)
open SpreadNeighborTurn (equations)
open SpreadNeighborAtlas (live owner orientation subst_orientation)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def destination (A : Program) (d y : PTm n) := inst2 A.connect.install.base.complement d y

def reference (A : Program) (G d z y : PTm n) :=
  let N := inst1 A.base.size y
  let X := A.representativeMap z (A.reprAt (A.destination d y) z) (A.slot d y)
  rightMap G (pad X (inst1 A.base.size z) N) N N N

def rotation (A : Program) (d z y : PTm n) :=
  let R := A.compact.turnMatrix (A.destination d y) (orientation d) z
  pad R (inst1 A.base.size z) (inst1 A.base.size y)

def forward (A : Program) (F d z y : PTm n) :=
  let N := inst1 A.base.size y
  let Y := A.inverseMap z (A.reprAt (A.destination d y) z) (A.slot d y)
  let K := rightMap (pad Y (inst1 A.base.size z) N) F N N N
  rightMap (A.rotation d z y) K N N N

def backward (A : Program) (G d z y : PTm n) :=
  let N := inst1 A.base.size y
  let S := A.compact.turnInverse (A.destination d y) (orientation d) z
  rightMap (A.reference G d z y) (pad S (inst1 A.base.size z) N) N N N

ipra_subst destination
ipra_subst reference [subst_inst1,subst_representativeMap,subst_reprAt,subst_destination,
  subst_slot,subst_rightMap,subst_pad]
ipra_subst rotation [subst_inst1,subst_turnMatrix,subst_destination,subst_orientation,subst_pad]
ipra_subst forward [subst_inst1,subst_inverseMap,subst_reprAt,subst_destination,subst_slot,
  subst_rightMap,subst_pad,subst_rotation]
ipra_subst backward [subst_inst1,subst_reference,subst_turnInverse,subst_destination,subst_orientation,
  subst_rightMap,subst_pad]

variable {A : Program} {seed : PTm 1} {d x i F G s E V : PTm n}

theorem slot_turn (f : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    let y := pairT (succ i) x
    let z := pairT i x
    let B := A.sized seed
    let j := B.destination d y
    let r := B.reprAt j z
    let u := B.slot d y
    let L := inst1 A.params.forms y
    let M := inst1 A.base.size z
    let N := inst1 A.base.size y
    (Γ ⊢[PRAAx] inst1 A.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le M N) →
    (Γ ⊢[PRAAx] layout A.base.forms L M N (pairT u z) (pairT r z) (pairT u y) (pairT r y) s) →
    (Γ ⊢[PRAAx] inverse F G N) →
    (Γ ⊢[PRAAx] preserves A.base.forms L N
      (pairT zero (pairT (B.reprAt (owner d) y) y)) (pairT one (pairT u y)) F) →
    (Γ ⊢[PRAAx] supported E M) →
    (Γ ⊢[PRAAx] same (rightMap F V N N one) E N one) →
    (Γ ⊢[PRAAx] equations (B.forward F d z y) (B.backward G d z y) V E
      (B.reference G d z y) (B.rotation d z y) N ⋏
      preserves B.forms L N (pairT zero (pairT (owner d) y)) (pairT one (pairT j y))
        (B.forward F d z y)) := by
  intro y z B j r u L M N e dim forms inv p m a
  have hi : Γ ⊢[PRAAx] lt i (inst1 (A.sized seed).height x) := le_trans (le_succ_self _) ht
  have g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x) := by
    ipra_elim f at i with [hi] using [subst_level]
  have q := slot_transfer ht g h e dim forms inv p
  have hr : Γ ⊢[PRAAx] lt (orientation d) (inst2 B.compact.orders j z) := slot_range f ht h
  exact turn_chart (A := B) (i := i) (x := x) (j := j) hr e dim forms q.andE₁ q.andE₂ m
    (carry (B.inverseMap z r u) m a)

#print axioms slot_turn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
