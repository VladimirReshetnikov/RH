import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTracePrograms

/-! The determinant equality at the actual prime and parameter uses
the original trace field and the two calculated local stacks.
Separate the volume and gamma tests from all valuation hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (identity paired)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (c : Changes) (a : Data 1) (r : PTm 1)

def twistTests (p x : PTm n) :=
  let f := atInput (a.field r) x
  let d := inst2 (degree a) p x
  let P := inst2 c.twistLeft p x
  let Q := inst2 c.twistRight p x
  paired f.F (twisted f P Q d).D f.D f.Z f.degree ⋏
    gamma f.modulus f.degree f.G (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d

theorem identity_at (p x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (g : Γ ⊢[PRAAx] c.twistTests a r p x) :
    Γ ⊢[PRAAx] identity (atInput (a.field r) x) (scalarAt r x)
      (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
      (inst2 c.selectedLeft p x) (inst2 (degree a) p x)
      (inst2 c.selectedRight p x) (inst2 (degree a) p x) := by
  rw [left_at,right_at]
  exact computed (atInput (a.field r) x) (scalarAt r x) (inst2 (degree a) p x)
    (inst2 c.twistLeft p x) (inst2 c.twistRight p x)
    (inst2 c.selectedLeft p x) (inst2 c.selectedRight p x)
    (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x)
    hm hr (width_at a r p x) g.andE₁ g.andE₂

#print axioms identity_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Changes
