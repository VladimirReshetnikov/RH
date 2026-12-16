import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameMarks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameListProgram

/-! # Generate the marked frame list of each retained pair -/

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


/-- The projection and term label programs are separate from the filter.
They run on a pair or a term before the common list parameter is available. -/
structure FrameProgram where
  project : PTm 2
  mark : PTm 2
  source : ListProgram

namespace FrameProgram

def list (D : FrameProgram) (C : FrameLattices) : FrameList :=
  ⟨D.project,D.mark,D.source.keep C⟩

def context (D : FrameProgram) (K : PTm 2) (w a : PTm n) :=
  let t := inst2 (term K (row K)) w a
  FrameList.context (inst2 D.mark t a) (inst2 D.project w a) a

def choices (D : FrameProgram) (K : PTm 2) (w a : PTm (n+1)) : MarkChoices n :=
  let x := D.context K w a
  ⟨⟨chartAt D.source.chart x, repAt D.source.representative x⟩,
    inst1 D.source.formCode x, inst1 D.source.actionCode x⟩

def check (D : FrameProgram) (C : FrameLattices) (S : Reference)
    (K X P label d : PTm 2) (w a H s y M B N Y R G b r f : PTm (n+1)) :=
  let E := D.choices K w a
  let h := inst2 D.project w a
  frameChecks (D.list C) S K X P label d w a H s y B N Y
    (le (C.chartCount E.chart E.formCode E.actionCode r) R) ⋏
    D.source.checks C (M*B) (D.context K w a) G b r (inst2 S.label h Y) f

theorem marked_of_check {D : FrameProgram} {w a H s y M B N Y R G b r f : PTm (n+1)}
    {Δ : List (Fm PTm (n+1))}
    (ok : Δ ⊢[PRAAx] D.check C S K X P label d w a H s y M B N Y R G b r f) :
    Δ ⊢[PRAAx] markedRow (D.choices K w a) C (D.list C) S K X P label d w a H s y M B N Y R G b r f :=
  .andI ok.andE₁ (ListProgram.markedTests_of_checks ok.andE₂
    (fst_pair (inst2 D.mark (inst2 (term K (row K)) w a) a) (pairT (inst2 D.project w a) a)))

def checks (D : FrameProgram) (C : FrameLattices) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R G b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    check D C S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift G) (Syn.shift b) (Syn.shift r) (Syn.shift f))

def tableChoices (D : FrameProgram) (mixed : Bool) (tag X g : PTm 2)
    (H s M B z y v x : PTm n) : MarkChoices n :=
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  D.choices (filter mixed tag X g) (var 0) (data (Syn.shift M) (Syn.shift B) A)

theorem marked_of_checks {D : FrameProgram}
    (ok : Γ ⊢[PRAAx] D.checks C S mixed tag X g P label d H s M B z y v x N Y R G b r f) :
    Γ ⊢[PRAAx] markedRows (D.tableChoices mixed tag X g H s M B z y v x) C (D.list C)
      S mixed tag X g P label d H s M B z y v x N Y R G b r f :=
  .allI (.impI (marked_of_check (ok.allOpen.wk.impE Prf.hyp0)))

#print axioms marked_of_checks

end FrameProgram

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
