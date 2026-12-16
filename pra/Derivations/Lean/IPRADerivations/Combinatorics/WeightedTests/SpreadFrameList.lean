import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameProjection
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Frame numbers from a finite list of individual terms

For a fixed mark and reference index, enumerate the terms allowed over
that index. A term's rank in this list is a frame number. The list may
contain extra terms, provided its total length fits the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel sel_rank rank_lt_size)

structure FrameList where
  project : PTm 2
  mark : PTm 2
  keep : PTm 2

namespace FrameList

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : FrameList}
variable {A B N M x y i j h R U b r f t u v w : PTm n}
variable {K L D tag d : PTm 2} {S : Reference}

def context (a h x : PTm n) := pairT a (pairT h x)
def number (F : FrameList) (t a h x : PTm n) := rank F.keep t (context a h x)
def member (F : FrameList) (t a h x : PTm n) :=
  neg (inst2 F.keep t (context a h x) ≐ zero)

ipra_subst context
ipra_subst number [rank]
ipra_subst member

theorem number_lt (ht : Γ ⊢[PRAAx] lt t N) (ok : Γ ⊢[PRAAx] F.member t A h x)
    (cap : Γ ⊢[PRAAx] le (F.number N A h x) U) :
    Γ ⊢[PRAAx] lt (F.number t A h x) U :=
  le_trans (rank_lt_size F.keep ht ok) cap

theorem number_injective {h' : PTm n} (ht : Γ ⊢[PRAAx] lt t N) (hu : Γ ⊢[PRAAx] lt u N)
    (left : Γ ⊢[PRAAx] F.member t A h x) (right : Γ ⊢[PRAAx] F.member u B h' x)
    (mark : Γ ⊢[PRAAx] A ≐ B) (proj : Γ ⊢[PRAAx] h ≐ h')
    (eq : Γ ⊢[PRAAx] F.number t A h x ≐ F.number u B h' x) : Γ ⊢[PRAAx] t ≐ u := by
  have arg := Common.congrPairT mark (Common.congrPairT proj (.eqRefl x))
  exact (sel_rank F.keep ht left).eqSymm.eqTrans
    ((FilteredEnumerationCode.sel_congr F.keep eq (.eqRefl N) arg).eqTrans (sel_rank F.keep hu right))

def readMark (F : FrameList) (L : PTm 2) : PTm 2 := inst2 F.mark L (var 1)
def frame (F : FrameList) (L D : PTm 2) : PTm 2 :=
  F.number D (F.readMark L) F.project (var 1)
def code (F : FrameList) (L D : PTm 2) : FrameCode :=
  ⟨F.project,F.readMark L,F.frame L L,F.frame L D⟩

theorem mark_at (F : FrameList) (L : PTm 2) (i x : PTm n) :
    inst2 (F.readMark L) i x = inst2 F.mark (inst2 L i x) x := by
  ipra_eval [readMark]

theorem frame_at (F : FrameList) (L D : PTm 2) (i x : PTm n) :
    inst2 (F.frame L D) i x =
      F.number (inst2 D i x) (inst2 (F.readMark L) i x) (inst2 F.project i x) x := by
  simp only [frame,inst2,subst_number,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

#print axioms number_lt
#print axioms number_injective

end FrameList
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
