import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermSelection

/-! # Compare the actual label range with uniform chart estimates -/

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


open LeanProofs.IPRA.Foundations.FilteredTriples (subst_data subst_count)

namespace TermTable

variable {T : TermTable} {p : PTm n}

open LeanProofs.IPRA.Foundations.LabelRange (size_le)

/-- A chart estimate suffices even when the two masks use different
charts. It need only be checked for rows that survive the filter. -/
def chartBounds (T : TermTable) (C : FrameLattices) (K : PTm 2) (J a r R : PTm n) :=
  let E := (T.program C K).choices K (var 0) (Syn.shift a)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    le (C.chartCount E.chart E.formCode E.actionCode (Syn.shift r)) (Syn.shift R))

theorem spanSize_le_of_charts
    (ok : Γ ⊢[PRAAx] T.checks C S mixed tag X g label d H s M B z y v x N Y G b r f)
    (pos : Γ ⊢[PRAAx] le one R)
    (cap : let K := filter mixed tag X g
           let p := payload H s z y v x
           Γ ⊢[PRAAx] T.chartBounds C K (count K M B p) (data M B p) r R) :
    let K := filter mixed tag X g
    let p := payload H s z y v x
    Γ ⊢[PRAAx] le (T.spanSize C K (count K M B p) (data M B p)) R := by
  intro K p
  have rows := FrameProgram.marked_of_checks (program_checks zero ok (le_refl _))
  refine size_le _ _ _ pos (.allI (.impI ?_))
  rw [FrameList.mark_at]
  simp only [K,p,Syn.shift,subst_count,subst_data,subst_payload]
  have bound := cap.allOpen.wk.impE Prf.hyp0
  simp only [Syn.shift,subst_count,subst_data,subst_payload] at bound
  have entry := rows.allOpen.wk.impE Prf.hyp0
  have active := entry.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have tests := FrameLattices.keyed_of_markedTests entry.andE₂ (term_bounds Prf.hyp0).andE₁ active
  exact lt_of_lt_of_le tests.andE₁ bound

#print axioms spanSize_le_of_charts

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
