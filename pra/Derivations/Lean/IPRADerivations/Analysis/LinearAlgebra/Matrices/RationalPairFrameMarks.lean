import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameSelection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedSelection

/-! # Apply the modular stabilizer count at both pair masks -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row term term_bounds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalSplitColumn.FrameChoice (Representative)
open RationalLatticeBox (FrameLattices)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mixed : Bool} {tag X g P label d : PTm 2} {F : FrameList} {S : Reference}
variable {H s M B z y v x w N Y R G b r f : PTm n}
variable {C : FrameLattices} {a : PTm n} {K : PTm 2}

/-- Both source codes are shared by the terms in this list. -/
structure MarkChoices (n : ℕ) extends Choices n where
  formCode : PTm (n+1)
  actionCode : PTm (n+1)

variable {D : MarkChoices n}

def markedRow (D : MarkChoices n) (C : FrameLattices) (F : FrameList) (S : Reference)
    (K X P label d : PTm 2) (w a H s y M B N Y R G b r f : PTm (n+1)) :=
  let t := inst2 (term K (row K)) w a
  let h := inst2 F.project w a
  let ctx := FrameList.context (inst2 F.mark t a) h a
  frameChecks F S K X P label d w a H s y B N Y
    (le (C.chartCount D.chart D.formCode D.actionCode r) R) ⋏
    C.markedTests D.formCode D.actionCode (inst2 F.mark t a) D.chart D.representative
      F.keep (M*B) ctx G b r (inst2 S.label h Y) f

def markedRows (D : MarkChoices n) (C : FrameLattices) (F : FrameList) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R G b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    markedRow D C F S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift G) (Syn.shift b) (Syn.shift r) (Syn.shift f))

theorem chosen_of_marked
    (ok : Γ ⊢[PRAAx] markedRows D C F S mixed tag X g P label d H s M B z y v x N Y R G b r f) :
    Γ ⊢[PRAAx] chosenRows D.toChoices C F S mixed tag X g P label d H s M B z y v x N Y R G b r f := by
  refine .allI (.impI ?_)
  have entry := ok.allOpen.wk.impE Prf.hyp0
  have fields := entry.andE₁
  have tail := fields.andE₂.andE₂.andE₂
  have terms := tail.andE₂.andE₂
  have tests := FrameLattices.keyed_of_markedTests entry.andE₂ (term_bounds Prf.hyp0).andE₁ terms.andE₁
  have small := lt_of_lt_of_le tests.andE₁ tail.andE₂.andE₁
  exact .andI (.andI fields.andE₁ (.andI fields.andE₂.andE₁
    (.andI fields.andE₂.andE₂.andE₁ (.andI tail.andE₁ (.andI small terms))))) tests.andE₂

#print axioms chosen_of_marked

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
