import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFramePrograms

/-! The original comparison consists only of rectangular entry
congruences at the fixed trace datum. The volume ratio at the prime
uses the two frame lifts, independently of the chosen family matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (paired)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1) (r : PTm 1)

def original (x : PTm n) :=
  coordinates (atInput (a.field r) x) (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (scalarAt f.coordsLeft x) (scalarAt f.coordsRight x) (width a x)

def ratio (p x : PTm n) :=
  let b := atInput (a.field r) x
  paired b.F (frameGram b (inst2 f.twistLeft p x) (inst2 f.twistRight p x) (width a x)).D
    (frameGram b (scalarAt f.baseLeft x) (scalarAt f.baseRight x) (width a x)).D b.Z b.degree

theorem volume_at (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (c : Γ ⊢[PRAAx] f.original a r x) (v : Γ ⊢[PRAAx] f.ratio a r p x) :
    let b := atInput (a.field r) x
    Γ ⊢[PRAAx] paired b.F (twisted b (inst2 (f.changes a).twistLeft p x)
      (inst2 (f.changes a).twistRight p x) (inst2 (Changes.degree a) p x)).D b.D b.Z b.degree := by
  intro b
  rw [left_at,right_at,degree_at]
  exact volume b (scalarAt f.baseLeft x) (scalarAt f.baseRight x)
    (inst2 f.twistLeft p x) (inst2 f.twistRight p x) (scalarAt f.coordsLeft x)
    (scalarAt f.coordsRight x) (width a x) hm (width_at a r x) v c

#print axioms volume_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
