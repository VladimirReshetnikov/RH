import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairFrameRealization
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChosenRows

/-! # Frame counts using explicit choices of class and term representatives -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row term)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalSplitColumn.FrameChoice (Data Lift)
open RationalLatticeBox (FrameLattices)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mixed : Bool} {tag X g P label d : PTm 2} {F : FrameList} {S : Reference}
variable {H s M B z y v x w N Y R G b r f : PTm n}
variable {C : FrameLattices} {a : PTm n} {K : PTm 2}

/-- Common data, conjugation and a reference address are fixed at the
pair-table row. Only the individual lift reads the retained term index. -/
structure Choices (n : ℕ) where
  common : Data (n+1)
  conjugation : PTm (n+1)
  reference : PTm (n+1)
  lift : Lift (n+2)

variable {D : Choices n}

def chosenRow (D : Choices n) (C : FrameLattices) (F : FrameList) (S : Reference)
    (K X P label d : PTm 2) (w a H s y M B N Y R G b r f : PTm (n+1)) :=
  let t := inst2 (term K (row K)) w a
  let h := inst2 F.project w a
  let ctx := FrameList.context (inst2 F.mark t a) h a
  frameFields F S K X P label d w a H s y B N Y R ⋏
    C.minimumTests D.common D.lift D.conjugation D.reference F.keep (M*B) ctx G b r (inst2 S.label h Y) f

def chosenRows (D : Choices n) (C : FrameLattices) (F : FrameList) (S : Reference) (mixed : Bool) (tag X g P label d : PTm 2)
    (H s M B z y v x N Y R G b r f : PTm n) :=
  let K := filter mixed tag X g
  let A := payload (Syn.shift H) (Syn.shift s) (Syn.shift z) (Syn.shift y) (Syn.shift v) (Syn.shift x)
  Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) A) ⟶
    chosenRow D C F S K X P label d (var 0) (data (Syn.shift M) (Syn.shift B) A)
      (Syn.shift H) (Syn.shift s) (Syn.shift y) (Syn.shift M) (Syn.shift B)
      (Syn.shift N) (Syn.shift Y) (Syn.shift R) (Syn.shift G) (Syn.shift b) (Syn.shift r) (Syn.shift f))

theorem realized_of_chosen
    (ok : Γ ⊢[PRAAx] chosenRows D C F S mixed tag X g P label d H s M B z y v x N Y R G b r f) :
    Γ ⊢[PRAAx] realizedRows C F S mixed tag X g P label d H s M B z y v x N Y R G b r f := by
  refine .allI (.impI ?_)
  have rw := ok.allOpen.wk.impE Prf.hyp0
  exact .andI rw.andE₁ (FrameLattices.tests_of_minimum rw.andE₂)

#print axioms realized_of_chosen

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
