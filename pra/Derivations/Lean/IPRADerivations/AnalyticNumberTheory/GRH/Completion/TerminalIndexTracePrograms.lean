import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexComputed

/-! Compile the changed stacks at the actual width of the sampled
trace field. The six inputs are ordinary primitive recursive tables
in the prime and the original parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

structure Changes where
  twistLeft : PTm 2
  twistRight : PTm 2
  selectedLeft : PTm 2
  selectedRight : PTm 2
  scalarLeft : PTm 2
  scalarRight : PTm 2

namespace Changes

variable {n : ℕ} {Γ : List (Fm PTm n)} (c : Changes) (a : Data 1) (r : PTm 1)

def degree := scalarAt (TerminalThetaPolynomial.degree (pred a.degree)) (var 1 : PTm 2)

def rows := scalarAt (a.rows*a.classes) (var 1 : PTm 2)

def leftTable :=
  leftProgram c.twistLeft c.selectedLeft c.scalarLeft (scalarAt r (var 1)) (degree a)
    (rows a) (scalarAt a.columns (var 1))

def rightTable :=
  rightProgram c.twistRight c.selectedRight c.scalarRight (scalarAt r (var 1)) (degree a)
    (rows a) (scalarAt a.columns (var 1))

theorem left_at (p x : PTm n) :
    inst2 (c.leftTable a r) p x =
      leftProgram (inst2 c.twistLeft p x) (inst2 c.selectedLeft p x) (inst2 c.scalarLeft p x)
        (scalarAt r x) (inst2 (degree a) p x) (scalarAt (a.rows*a.classes) x) (scalarAt a.columns x) := by
  simp only [leftTable,rows,inst2,subst_leftProgram,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem right_at (p x : PTm n) :
    inst2 (c.rightTable a r) p x =
      rightProgram (inst2 c.twistRight p x) (inst2 c.selectedRight p x) (inst2 c.scalarRight p x)
        (scalarAt r x) (inst2 (degree a) p x) (scalarAt (a.rows*a.classes) x) (scalarAt a.columns x) := by
  simp only [rightTable,rows,inst2,subst_rightProgram,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem width_at (p x : PTm n) :
    Γ ⊢[PRAAx] (atInput (a.field r) x).entryDegree ≐ inst2 (degree a) p x + inst2 (degree a) p x := by
  simp only [degree,inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  change Γ ⊢[PRAAx] scalarAt (TerminalThetaRows.width (pred a.degree)) x ≐ _
  simp only [TerminalThetaRows.width,scalarAt,PTm.subst_add]
  exact .eqRefl _

#print axioms left_at
#print axioms right_at
#print axioms width_at

end Changes
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
