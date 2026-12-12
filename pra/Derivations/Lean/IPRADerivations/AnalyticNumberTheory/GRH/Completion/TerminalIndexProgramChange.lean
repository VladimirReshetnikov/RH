import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPaddedChange

/-! The crossed Gram attached to a pair of polynomial programs has
the desired full determinant change. Only the common storage width
and positivity of the monic degree are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (changed det forward forward_of_stacks leftChange rightChange
  subst_leftChange subst_rightChange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twisted (a : Data n) (P Q d : PTm n) :=
  changed a (pad P d a.rowCount a.columnCount) (pad Q d a.rowCount a.columnCount)

def localGram (a : Data n) (P Q A B d : PTm n) :=
  changed a (left P A d a.rowCount a.columnCount) (right Q B d a.rowCount a.columnCount)

theorem changes (a : Data n) (P Q A B d : PTm n) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) :
    Γ ⊢[PRAAx] leftChange (twisted a P Q d).left (localGram a P Q A B d).left
        a.entryDegree a.rowCount a.columnCount A d ⋏
      rightChange (twisted a P Q d).right (localGram a P Q A B d).right
        a.entryDegree a.rowCount a.columnCount B d := by
  ipra_rw [hw] using [subst_leftChange,subst_rightChange]
  exact .andI (left_change P A d a.rowCount a.columnCount) (right_change Q B d a.rowCount a.columnCount)

theorem forward_program (a : Data n) (P Q A B d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) :
    Γ ⊢[PRAAx] forward a.F (det a a.columnCount A d) (det a a.columnCount B d)
      (twisted a P Q d).D (localGram a P Q A B d).D a.degree := by
  have e := changes a P Q A B d hw
  exact forward_of_stacks a _ _ _ _ _ _ _ _ hm e.andE₁ e.andE₂

#print axioms changes
#print axioms forward_program

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
