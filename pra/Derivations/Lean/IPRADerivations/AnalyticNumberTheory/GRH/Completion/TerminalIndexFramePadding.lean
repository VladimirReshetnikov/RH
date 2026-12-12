import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueGram

/-! Reserve one degree doubling for frame coordinates and another for
the actual local index change. Padding preserves both the transpose
used with the conjugate data and the direct right stack. -/

set_option autoImplicit false
set_option maxHeartbeats 265000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open TerminalCrossStack (at_adjoint at_stack subst_adjoint subst_stack)
open TerminalIndexSplit (leftChange rightChange subst_tableAt rect)
open TerminalIndexedMatrix (sameRow)
open private dot identical from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexRectangular

variable {n : ℕ} {Γ : List (Fm PTm n)}

def full (P d h k : PTm n) := pad (pad P d h k) (d+d) h k

ipra_subst full [subst_pad]

private theorem adj (P d h k z : PTm n) :
    Γ ⊢[PRAAx] rect (TerminalCrossStack.adjoint (full P d h k) ((d+d)+(d+d)) h k z)
      (TerminalCrossStack.adjoint (pad P d h k) (d+d) h k z) k h := by
  unfold full rect sameRow
  ipra_enter [hi,hj] using [subst_pad,subst_adjoint]
  exact (read_left _ _ _ _ _ _ _ hi hj).eqTrans (at_adjoint _ _ _ _ _ _ _ hi hj).eqSymm

private theorem direct (Q d h k z : PTm n) :
    Γ ⊢[PRAAx] rect (TerminalCrossStack.stack false (full Q d h k) ((d+d)+(d+d)) h k z)
      (TerminalCrossStack.stack false (pad Q d h k) (d+d) h k z) h k := by
  unfold full rect sameRow
  ipra_enter [hi,hj] using [subst_pad,subst_stack]
  exact (read_right _ _ _ _ _ _ _ hi hj).eqTrans (at_stack false _ _ _ _ _ _ _ hi hj).eqSymm

theorem frame_left (P A d h k : PTm n) :
    Γ ⊢[PRAAx] leftChange (full P d h k) (pad (left P A d h k) (d+d) h k)
      ((d+d)+(d+d)) h k A d := by
  unfold leftChange rect sameRow
  apply Prf.allI
  simp only [Syn.shift,subst_full,subst_pad,subst_left,PTm.subst_add]
  ipra_enter [hi,hj] using [subst_full,subst_pad,subst_left,subst_tableAt,subst_adjoint,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (read_left _ _ _ _ _ _ _ hi hj).eqSymm)
  exact (dot (identical _ _ _) (adj _ _ _ _ _) hi hj).eqTrans (left_dot _ _ _ _ _ _ _ _ hi hj).eqSymm

theorem frame_right (Q B d h k : PTm n) :
    Γ ⊢[PRAAx] rightChange (full Q d h k) (pad (right Q B d h k) (d+d) h k)
      ((d+d)+(d+d)) h k B d := by
  unfold rightChange rect sameRow
  apply Prf.allI
  simp only [Syn.shift,subst_full,subst_pad,subst_right,PTm.subst_add]
  ipra_enter [hi,hj] using [subst_full,subst_pad,subst_right,subst_tableAt,subst_stack,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (read_right _ _ _ _ _ _ _ hi hj).eqSymm)
  exact (dot (direct _ _ _ _ _) (identical _ _ _) hi hj).eqTrans (right_dot _ _ _ _ _ _ _ _ hi hj).eqSymm

#print axioms frame_left
#print axioms frame_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
