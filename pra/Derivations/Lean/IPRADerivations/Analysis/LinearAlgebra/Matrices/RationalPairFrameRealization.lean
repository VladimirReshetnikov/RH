import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLatticeTests

/-! # Count the individual terms of both pair selections by lattice words

A single positive definite integral form serves all the retained rows.
Each residue comes from a lattice basis and a list of columns.
The label determining the radix is read at the projected reference. -/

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
variable {H s M B z y v x w N Y R G b r f : PTm n}

open RationalLatticeBox (FrameWords FrameLattices)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

variable {C : FrameLattices} {a : PTm n} {K : PTm 2}

def realizedRow (C : FrameLattices) (F : FrameList) (S : Reference) (K X P label d : PTm 2)
    (w a H s y M B N Y R G b r f : PTm n) :=
  let t := inst2 (term K (row K)) w a
  let h := inst2 F.project w a
  let ctx := FrameList.context (inst2 F.mark t a) h a
  frameFields F S K X P label d w a H s y B N Y R ⋏
    C.tests F.keep (M*B) ctx G b r (inst2 S.label h Y) f

ipra_subst realizedRow [subst_frameFields,FrameList.subst_context,FrameLattices.subst_tests]

theorem frame_of_words (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hr : Γ ⊢[PRAAx] le one r)
    (fp : Γ ⊢[PRAAx] le one f) (rb : Γ ⊢[PRAAx] le r b)
    (ok : Γ ⊢[PRAAx] realizedRow C F S K X P label d w a H s y M B N Y R G b r f) :
    Γ ⊢[PRAAx] frameTest F S K X P label d w a H s y M B N Y R b r f := by
  unfold realizedRow at ok
  ipra_rcases ok as ⟨fields,words⟩
  refine .andI fields ?_
  ipra_rw [fields.andE₂.andE₁] using [frameExponent]
  exact FrameWords.count sg pg ig hb hf hr fp rb (FrameLattices.realize sg pg ig hb hf hr words)

def realizedRows (C : FrameLattices) (F : FrameList) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R G b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    realizedRow C F S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift G) (Syn.shift b) (Syn.shift r) (Syn.shift f))

ipra_subst realizedRows [Syn.shift_subst,Syn.subst_shift,subst_realizedRow,subst_count,subst_data,subst_payload]

theorem frame_tests_of_words (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hr : Γ ⊢[PRAAx] le one r)
    (fp : Γ ⊢[PRAAx] le one f) (rb : Γ ⊢[PRAAx] le r b)
    (ok : Γ ⊢[PRAAx] realizedRows C F S mixed tag X g P label d H s M B z y v x N Y R G b r f) :
    Γ ⊢[PRAAx] frameTests F S mixed tag X g P label d H s M B z y v x N Y R b r f := by
  unfold frameTests
  ipra_enter [hw] with [sg,pg,ig,hb,hf,hr,fp,rb] using [subst_symmetric,
    subst_positivePivots,subst_integerMatrix,subst_count,subst_payload,subst_frameTest,subst_data]
  exact frame_of_words sg pg ig hb hf hr fp rb (ok.allOpen.wk.impE hw)

#print axioms frame_of_words
#print axioms frame_tests_of_words

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
