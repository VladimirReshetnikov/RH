import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameVolume

/-! Compile both twisted coordinate programs on the actual trace field.
The two original frames and the family coordinates are fixed before the
choice of the prime. Only the twisted frames and local changes vary. -/

set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

structure Frames where
  baseLeft : PTm 1
  baseRight : PTm 1
  coordsLeft : PTm 1
  coordsRight : PTm 1
  twistLeft : PTm 2
  twistRight : PTm 2
  selectedLeft : PTm 2
  selectedRight : PTm 2
  scalarLeft : PTm 2
  scalarRight : PTm 2

namespace Frames

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)

def width (x : PTm n) := scalarAt (pred a.degree+pred a.degree) x

def changes : Changes where
  twistLeft := left f.twistLeft (scalarAt f.coordsLeft (var 1))
    (width a (var 1)) (Changes.rows a) (scalarAt a.columns (var 1))
  twistRight := right f.twistRight (scalarAt f.coordsRight (var 1))
    (width a (var 1)) (Changes.rows a) (scalarAt a.columns (var 1))
  selectedLeft := f.selectedLeft
  selectedRight := f.selectedRight
  scalarLeft := f.scalarLeft
  scalarRight := f.scalarRight

theorem left_at (p x : PTm n) :
    inst2 (f.changes a).twistLeft p x =
      left (inst2 f.twistLeft p x) (scalarAt f.coordsLeft x) (width a x)
        (scalarAt (a.rows*a.classes) x) (scalarAt a.columns x) := by
  simp only [changes,width,Changes.rows,inst2,subst_left,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem right_at (p x : PTm n) :
    inst2 (f.changes a).twistRight p x =
      right (inst2 f.twistRight p x) (scalarAt f.coordsRight x) (width a x)
        (scalarAt (a.rows*a.classes) x) (scalarAt a.columns x) := by
  simp only [changes,width,Changes.rows,inst2,subst_right,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem degree_at (p x : PTm n) : inst2 (Changes.degree a) p x = width a x + width a x := by
  simp only [Changes.degree,width,inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  simp only [scalarAt,TerminalThetaPolynomial.degree,PTm.subst_add]

theorem width_at (r : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] (atInput (a.field r) x).entryDegree ≐
      (width a x+width a x)+(width a x+width a x) := by
  have w := Changes.width_at (Γ := Γ) a r zero x
  rw [degree_at] at w
  exact w

#print axioms left_at
#print axioms right_at
#print axioms degree_at
#print axioms width_at

end Frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
