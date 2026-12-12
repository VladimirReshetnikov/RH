import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSlotTurn

/-! Table programs for the oriented maps. Each raw input is
indexed by a shell mark and a class, without an orientation.
The reference basis is computed once at those same indices. Its
readback needs only the owner and mark projections, even for
numbers outside the range of the pairing function. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (record subst_record owner subst_owner owner_at mark subst_mark mark_at
  orientation)
open SpreadNeighborSource (oriented original member dimension)
open SpreadNeighborPadding (pad subst_pad)
open SpreadNeighborIsometries (Matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (F : PTm 2) (d y : PTm n) := inst2 F (mark d) (pairT (owner d) y)

def mapProgram (A : Program) (F : PTm 2) : PTm 2 :=
  A.forward (input F (var 0) (var 1)) (var 0) (inst1 previous (var 1)) (var 1)

def inverseProgram (A : Program) (G : PTm 2) : PTm 2 :=
  A.backward (input G (var 0) (var 1)) (var 0) (inst1 previous (var 1)) (var 1)

def basisProgram (A : Program) (G : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  let d := record (fstT (var 1)) (var 0) zero
  A.reference (inst2 G (var 0) (var 1)) d (inst1 previous y) y

def targetProgram (E : PTm 1) : PTm 2 := inst1 E (var 1)

def orientedMaps (A : Program) (U : Matrices) (F G : PTm 2) (E : PTm 1) : Matrices :=
  {U with
    map := A.mapProgram F
    inverse := A.inverseProgram G
    reference := A.basisProgram G
    distinguished := targetProgram E
    oriented := oriented A.connect.install.source A.base.size}

ipra_subst input [subst_owner,subst_mark]

variable {A : Program} {d y z j : PTm n}

theorem map_at (A : Program) (F : PTm 2) (d y : PTm n) :
    inst2 (A.mapProgram F) d y = A.forward (input F d y) d (inst1 previous y) y := by
  ipra_eval [mapProgram,subst_forward,subst_input,subst_inst1]

theorem inverse_at (A : Program) (G : PTm 2) (d y : PTm n) :
    inst2 (A.inverseProgram G) d y = A.backward (input G d y) d (inst1 previous y) y := by
  ipra_eval [inverseProgram,subst_backward,subst_input,subst_inst1]

theorem target_read (E : PTm 1) (j y : PTm n) :
    inst2 (targetProgram E) j y = inst1 E y := by
  ipra_eval [targetProgram,subst_inst1]

theorem reference_at (A : Program) (G d y z : PTm n) :
    Γ ⊢[PRAAx] A.reference G (record (owner d) (mark d) zero) z y ≐ A.reference G d z y := by
  have e : Γ ⊢[PRAAx] A.destination (record (owner d) (mark d) zero) y ≐ A.destination d y :=
    same_class A.connect.base.complement d y
  have s : Γ ⊢[PRAAx] A.slot (record (owner d) (mark d) zero) y ≐ A.slot d y :=
    congrAdd (congrMul (owner_at _ _ _) (.eqRefl _)) (mark_at _ _ _)
  dsimp only [reference]
  ipra_rw [e,s] using [subst_representativeMap,subst_reprAt,subst_pad,
    Analysis.GaussianRationalRightMapRank.subst_rightMap]

theorem basis_for (A : Program) (G : PTm 2) (m t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (A.basisProgram G) m (pairT t y) ≐
      A.reference (inst2 G m (pairT t y)) (record t m zero) (inst1 previous y) y := by
  ipra_eval [basisProgram,subst_reference,subst_record,subst_inst1,subst_inst2]

theorem basis_at (A : Program) (G : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (A.basisProgram G) (mark d) (pairT (owner d) y) ≐
      A.reference (input G d y) d (inst1 previous y) y :=
  (basis_for A G (mark d) (owner d) y).eqTrans (reference_at A _ d y _)

theorem rotation_at (A : Program) (d y j : PTm n)
    (e : Γ ⊢[PRAAx] original A.connect.install.source j y ≐ A.destination d y) :
    Γ ⊢[PRAAx] inst2 (oriented A.connect.install.source A.base.size) (orientation d) (pairT j y) ≐
      A.rotation d (inst1 previous y) y := by
  refine (SpreadNeighborSource.read _ _ _ _ _).eqTrans ?_
  change Γ ⊢[PRAAx] pad (A.compact.turnMatrix (original A.connect.install.source j y)
    (orientation d) (inst1 previous y)) _ _ ≐ _
  ipra_rw [e] using [subst_pad,subst_turnMatrix]

#print axioms basis_at
#print axioms rotation_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
