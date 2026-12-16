import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairBlockMark
import IPRADerivations.Combinatorics.WeightedTests.SpreadFramePairs

/-! # Per-row tests for projection to a common reference table

The frame list contains individual terms. A row needs two membership
checks, one list length bound and a matrix separating unequal marks.
The bound is taken only at a mark that occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open PairData (keep subst_keep required subst_required)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open FilteredTriples (data count out row col term subst_count subst_data)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameList (subst_member subst_number subst_over)

variable {mixed : Bool} {tag X g P label d : PTm 2} {F : FrameList} {S : Reference}
variable {H s M B z y v x w N Y R b r f : PTm n}

def frameChecks (F : FrameList) (S : Reference) (K X P label d : PTm 2)
    (w a H s y B N Y : PTm n) (bound : Fm PTm n) :=
  let i := inst2 (out K) w a
  let k := inst2 (row K) w a
  let m := inst2 (col K) w a
  let t := inst2 (term K (row K)) w a
  let u := inst2 (term K (col K)) w a
  let h := inst2 F.project w a
  let j := inst2 label w a
  lt h N ⋏ j ≐ inst2 S.label h Y ⋏ le (inst2 S.divisor h Y) (inst2 d w a) ⋏
    (neg (inst2 F.mark (i*B+k) a ≐ inst2 F.mark (i*B+m) a) ⟶
      separates H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s (inst2 P w a)) ⋏
    bound ⋏
    F.member t (inst2 F.mark t a) h a ⋏ F.member u (inst2 F.mark u a) h a

def frameFields (F : FrameList) (S : Reference) (K X P label d : PTm 2)
    (w a H s y B N Y R : PTm n) :=
  let t := inst2 (term K (row K)) w a
  frameChecks F S K X P label d w a H s y B N Y (lt (inst2 F.mark t a) R)

ipra_subst frameFields [frameChecks,subst_separates,subst_member]

def frameTest (F : FrameList) (S : Reference) (K X P label d : PTm 2)
    (w a H s y M B N Y R b r f : PTm n) :=
  let t := inst2 (term K (row K)) w a
  let h := inst2 F.project w a
  let j := inst2 label w a
  frameFields F S K X P label d w a H s y B N Y R ⋏
    le (F.number (M*B) (inst2 F.mark t a) h a) (pw b (frameExponent r j f))

ipra_subst frameTest [subst_frameFields,subst_number,frameExponent]

def frameTests (F : FrameList) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    frameTest F S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift b) (Syn.shift r) (Syn.shift f))

ipra_subst frameTests [Syn.shift_subst,Syn.subst_shift,subst_frameTest,subst_count,subst_data,subst_payload]

theorem frame_at
    (ok : Γ ⊢[PRAAx] frameTests F S mixed tag X g P label d H s M B z y v x N Y R b r f)
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x))) :
    Γ ⊢[PRAAx] frameTest F S (filter mixed tag X g) X P label d w
      (data M B (payload H s z y v x)) H s y M B N Y R b r f := by
  ipra_elim ok at w with [hw] using [frameTests,subst_frameTest,subst_count,subst_data,subst_payload]

theorem frame_listed
    (ok : Γ ⊢[PRAAx] frameTests F S mixed tag X g P label d H s M B z y v x N Y R b r f) :
    Γ ⊢[PRAAx] F.listed (filter mixed tag X g) label M B (payload H s z y v x) R b r f := by
  unfold FrameList.listed
  ipra_enter [hw] with [ok] using [subst_frameTests,subst_count,subst_data,subst_payload,subst_over,frameExponent]
  have entry := frame_at ok hw
  have test := entry.andE₁.andE₂.andE₂.andE₂
  have same := retained_mark F.mark hw test.andE₁
  ipra_rcases test.andE₂ as ⟨small,left,right⟩
  exact FrameList.over_of_agree _ _ same small left right entry.andE₂

theorem frame_projection
    (ok : Γ ⊢[PRAAx] frameTests F S mixed tag X g P label d H s M B z y v x N Y R b r f) :
    let K := filter mixed tag X g
    let J := count K M B (payload H s z y v x)
    let a := data M B (payload H s z y v x)
    Γ ⊢[PRAAx] S.projection label d F.project (F.pairCode K).decoder J N a Y (pairT J a) R r b f := by
  intro K J a
  refine FrameList.projection (frame_listed ok) ?_
  unfold projects
  ipra_enter [hw] with [ok] using [subst_frameTests,subst_count,subst_data,subst_payload]
  have test := (frame_at ok hw).andE₁
  exact .andI test.andE₁ (.andI test.andE₂.andE₁ test.andE₂.andE₂.andE₁)

#print axioms frame_listed
#print axioms frame_projection

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
