import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairListProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameListParameter

/-! # Read the projection and label of a pair from the individual terms -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row term term_bounds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalLatticeBox.FrameLattices (ListProgram chartAt repAt)
open RationalLatticeBox (FrameLattices)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mixed : Bool} {tag X g P label d : PTm 2} {F : FrameList} {S : Reference}
variable {H s M B z y v x w N Y R G b r f : PTm n}
variable {C : FrameLattices} {a : PTm n} {K : PTm 2}


namespace FrameProgram

variable {L : ListProgram} {home : PTm 2} {i h : PTm n}

/-- Read the reference index of the first term and compute each mark
from the term and its own reference, before invoking the list filter. -/
def ofTerms (L : ListProgram) (C : FrameLattices) (K home : PTm 2) : FrameProgram :=
  ⟨inst2 home (term K (row K)) (var 1), inst2 (L.value C) (var 0) (pairT home (var 1)), L.withLabel⟩

theorem project_at (L : ListProgram) (C : FrameLattices) (K home : PTm 2) (w a : PTm n) :
    inst2 (ofTerms L C K home).project w a =
      inst2 home (inst2 (term K (row K)) w a) a := by
  rw [inst2]
  simp only [ofTerms,subst_inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  rfl

theorem mark_at (L : ListProgram) (C : FrameLattices) (K home : PTm 2) (i a : PTm n) :
    inst2 (ofTerms L C K home).mark i a = inst2 (L.value C) i (pairT (inst2 home i a) a) := by
  rw [inst2]
  simp only [ofTerms,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  rfl

theorem mark_at_reference (L : ListProgram) (C : FrameLattices) (K : PTm 2)
    (e : Γ ⊢[PRAAx] inst2 home i a ≐ h) :
    Γ ⊢[PRAAx] inst2 (ofTerms L C K home).mark i a ≐ inst2 (L.value C) i (pairT h a) := by
  rw [mark_at]
  ipra_congr (inst2 (L.value C) (var 0) (pairT (var 1) (var 2)) : PTm 3)
    with [.eqRefl i,e,.eqRefl a] using [subst_inst2]

theorem member_of_typed
    (e : Γ ⊢[PRAAx] inst2 home i a ≐ h)
    (ok : Γ ⊢[PRAAx] L.withLabel.typed C i
      (FrameList.context (inst2 (ofTerms L C K home).mark i a) h a)) :
    let F := (ofTerms L C K home).list C
    Γ ⊢[PRAAx] F.member i (inst2 F.mark i a) h a :=
  ListProgram.keep_at_label ok (mark_at_reference L C K e).eqSymm

#print axioms mark_at_reference
#print axioms member_of_typed

end FrameProgram

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
