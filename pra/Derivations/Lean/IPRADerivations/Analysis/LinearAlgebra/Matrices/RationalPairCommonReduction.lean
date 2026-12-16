import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLabelCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermLabels

/-! # A common reduction gives agreement of marks and both memberships -/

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


open LeanProofs.IPRA.Foundations.FilteredTriples (out col term_at)
namespace FrameProgram

variable {L : ListProgram} {home : PTm 2} {i k h W A D p : PTm n}

def compatible (L : ListProgram) (C : FrameLattices) (K home : PTm 2) (i k a W A D : PTm n) :=
  let F := ofTerms L C K home
  let h := inst2 home i a
  let test := fun t => L.withLabel.typed C t (FrameList.context (inst2 F.mark t a) h a)
  inst2 home k a ≐ h ⋏ L.commonReduction C i k (pairT h a) W A D ⋏ test i ⋏ test k

theorem pair_of_compatible (ok : Γ ⊢[PRAAx] compatible L C K home i k a W A D) :
    let F := (ofTerms L C K home).list C
    let h := inst2 home i a
    Γ ⊢[PRAAx] inst2 F.mark i a ≐ inst2 F.mark k a ⋏
      F.member i (inst2 F.mark i a) h a ⋏ F.member k (inst2 F.mark k a) h a := by
  unfold compatible at ok
  ipra_rcases ok as ⟨same,common,left,right⟩
  have e := ListProgram.value_eq common
  have r := mark_at_reference L C K same
  exact .andI ((mark_at_reference L C K (.eqRefl (inst2 home i a))).eqTrans (e.eqTrans r.eqSymm))
    (.andI (member_of_typed (.eqRefl _) left) (member_of_typed same right))

private theorem flat_marks {mark : PTm 2}
    (e : Γ ⊢[PRAAx] inst2 mark (inst2 (term K (row K)) w (data M B p)) (data M B p) ≐
      inst2 mark (inst2 (term K (col K)) w (data M B p)) (data M B p)) :
    let a := data M B p
    let i := inst2 (out K) w a
    Γ ⊢[PRAAx] inst2 mark (i*B+inst2 (row K) w a) a ≐ inst2 mark (i*B+inst2 (col K) w a) a := by
  ipra_rw [term_at,term_at] at e using [subst_inst2]
  exact e

theorem frameChecks_of_compatible {budget : Fm PTm n}
    (ok : let a := data M B p
          Γ ⊢[PRAAx] compatible L C K home (inst2 (term K (row K)) w a)
            (inst2 (term K (col K)) w a) a W A D)
    (ref : let a := data M B p
           let h := inst2 home (inst2 (term K (row K)) w a) a
           Γ ⊢[PRAAx] lt h N ⋏ inst2 label w a ≐ inst2 S.label h Y ⋏
             le (inst2 S.divisor h Y) (inst2 d w a))
    (cap : Γ ⊢[PRAAx] budget) :
    Γ ⊢[PRAAx] frameChecks ((ofTerms L C K home).list C) S K X P label d w
      (data M B p) H s y B N Y budget := by
  have both := pair_of_compatible ok
  have e := flat_marks both.andE₁
  unfold frameChecks list
  simp only [project_at]
  refine .andI ref.andE₁ (.andI ref.andE₂.andE₁ (.andI ref.andE₂.andE₂
    (.andI (.impI (.botE _ (Prf.hyp0.impE e.wk))) (.andI cap both.andE₂))))

#print axioms pair_of_compatible
#print axioms frameChecks_of_compatible

end FrameProgram

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
