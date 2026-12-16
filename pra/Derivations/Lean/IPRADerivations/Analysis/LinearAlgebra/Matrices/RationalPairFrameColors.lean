import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameTest
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameColorCount

/-! # From separating colors on individual terms to the pair tests

Only lists over reference indices and marks occurring in the table
need a coloring. Use the corank of the projected reference row. -/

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

variable {C : FrameColors} {a : PTm n} {K : PTm 2}

def coloredRow (C : FrameColors) (F : FrameList) (S : Reference) (K X P label d : PTm 2)
    (w a H s y M B N Y R b r f : PTm n) :=
  let t := inst2 (term K (row K)) w a
  let h := inst2 F.project w a
  let ctx := FrameList.context (inst2 F.mark t a) h a
  frameFields F S K X P label d w a H s y B N Y R ⋏
    C.valid F.keep (M*B) ctx b r (inst2 S.label h Y) f ⋏ C.separates F.keep (M*B) ctx

ipra_subst coloredRow [subst_frameFields,FrameList.subst_context,FrameColors.subst_valid,
  FrameColors.subst_separates]

theorem frame_of_colors (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le one r)
    (ok : Γ ⊢[PRAAx] coloredRow C F S K X P label d w a H s y M B N Y R b r f) :
    Γ ⊢[PRAAx] frameTest F S K X P label d w a H s y M B N Y R b r f := by
  unfold coloredRow at ok
  ipra_rcases ok as ⟨fields,bounds,inj⟩
  refine .andI fields ?_
  ipra_rw [fields.andE₂.andE₁] using [frameExponent]
  exact FrameColors.single_count hb hr bounds inj

def colored (C : FrameColors) (F : FrameList) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    coloredRow C F S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift b) (Syn.shift r) (Syn.shift f))

ipra_subst colored [Syn.shift_subst,Syn.subst_shift,subst_coloredRow,subst_count,subst_data,subst_payload]

theorem frame_tests_of_colors (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le one r)
    (ok : Γ ⊢[PRAAx] colored C F S mixed tag X g P label d H s M B z y v x N Y R b r f) :
    Γ ⊢[PRAAx] frameTests F S mixed tag X g P label d H s M B z y v x N Y R b r f := by
  unfold frameTests
  ipra_enter [hw] with [hb,hr] using [subst_count,subst_payload,subst_frameTest,subst_data]
  exact frame_of_colors hb hr (ok.allOpen.wk.impE hw)

#print axioms frame_of_colors
#print axioms frame_tests_of_colors

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
