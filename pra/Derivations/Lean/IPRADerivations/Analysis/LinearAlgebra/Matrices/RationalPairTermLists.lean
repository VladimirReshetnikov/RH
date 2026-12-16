import IPRADerivations.Foundations.LabelRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanSupport

/-! # Recover the pair fields from term support and reference projection -/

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


open LeanProofs.IPRA.Foundations.LabelRange (size subst_size label_lt positive)
open LeanProofs.IPRA.Foundations.FilteredTriples (subst_data subst_count)
open FrameProgram (ofTerms)

namespace TermTable

variable {T : TermTable} {p : PTm n}

def program (T : TermTable) (C : FrameLattices) (K : PTm 2) :=
  ofTerms T.source C K T.home

def references (T : TermTable) (C : FrameLattices) (S : Reference)
    (K label d : PTm 2) (M B p N Y : PTm n) :=
  projects label d (T.program C K).project S.label S.divisor (count K M B p) N (data M B p) Y

ipra_subst references [subst_projects,subst_data,subst_count]

theorem fields_of_scan {budget : Fm PTm n}
    (ok : Γ ⊢[PRAAx] T.supportedTable C X g H s M B (data M B (payload H s z y v x)) y v)
    (ref : Γ ⊢[PRAAx] T.references C S (filter mixed tag X g) label d M B (payload H s z y v x) N Y)
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x)))
    (cap : Γ ⊢[PRAAx] budget) :
    let K := filter mixed tag X g
    let a := data M B (payload H s z y v x)
    Γ ⊢[PRAAx] frameChecks ((T.program C K).list C) S K X P label d w a H s y B N Y budget := by
  have projected := projects_at ref hw
  unfold program at projected
  rw [FrameProgram.project_at] at projected
  exact FrameProgram.frameChecks_of_compatible (retained_compatible ok hw) projected cap

/-- The first term determines the mark of each retained pair. -/
def spanSize (T : TermTable) (C : FrameLattices) (K : PTm 2) (J a : PTm n) :=
  size (((T.program C K).list C).readMark (term K (row K))) J a

ipra_subst spanSize [subst_size]

theorem positive_size (T : TermTable) (C : FrameLattices) (K : PTm 2) (J a : PTm n) :
    Γ ⊢[PRAAx] le one (T.spanSize C K J a) :=
  positive _ _ _

theorem mark_lt {J : PTm n} (T : TermTable) (C : FrameLattices) (K : PTm 2) (a : PTm n)
    (hw : Γ ⊢[PRAAx] lt w J) :
    Γ ⊢[PRAAx] lt (inst2 (T.program C K).mark (inst2 (term K (row K)) w a) a)
      (T.spanSize C K J a) := by
  have h := label_lt (((T.program C K).list C).readMark (term K (row K))) a hw
  rw [FrameList.mark_at] at h
  exact h

/-- Only the individual list tests remain at the projected row. -/
def listChecks (T : TermTable) (C : FrameLattices) (S : Reference) (K : PTm 2)
    (w a M B Y G b r f : PTm (n+1)) :=
  let D := T.program C K
  let h := inst2 D.project w a
  D.source.checks C (M*B) (D.context K w a) G b r (inst2 S.label h Y) f

def checks (T : TermTable) (C : FrameLattices) (S : Reference) (mixed : Bool)
    (tag X g label d : PTm 2) (H s M B z y v x N Y G b r f : PTm n) :=
  let K := filter mixed tag X g
  let p := payload H s z y v x
  T.supportedTable C X g H s M B (data M B p) y v ⋏
    T.references C S K label d M B p N Y ⋏
    Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) (Syn.shift p)) ⟶
      T.listChecks C S K (var 0) (Syn.shift (data M B p))
        (Syn.shift M) (Syn.shift B) (Syn.shift Y) (Syn.shift G)
        (Syn.shift b) (Syn.shift r) (Syn.shift f))

#print axioms fields_of_scan
#print axioms mark_lt

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
