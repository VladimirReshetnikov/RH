import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMatrixStack

/-! Both stack identities now hold for explicit polynomial programs,
at every Gaussian argument. The second half of the common width is
used for the factors in the two local basis matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open TerminalCrossStack (at_adjoint at_stack subst_adjoint subst_stack)
open TerminalIndexSplit (leftChange rightChange subst_tableAt rect)
open TerminalIndexedMatrix (sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_change (P A d h k : PTm n) :
    Γ ⊢[PRAAx] leftChange (pad P d h k) (left P A d h k) (d+d) h k A d := by
  unfold leftChange rect sameRow
  apply Prf.allI
  simp only [Syn.shift,subst_pad,subst_left,PTm.subst_add]
  ipra_enter [hi,hj] using [subst_pad,subst_left,subst_tableAt,subst_adjoint,subst_rightMap]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((left_dot _ _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    (at_adjoint _ _ _ _ _ _ _ hi hj).eqSymm)

theorem right_change (Q B d h k : PTm n) :
    Γ ⊢[PRAAx] rightChange (pad Q d h k) (right Q B d h k) (d+d) h k B d := by
  unfold rightChange rect sameRow
  apply Prf.allI
  simp only [Syn.shift,subst_pad,subst_right,PTm.subst_add]
  ipra_enter [hi,hj] using [subst_pad,subst_right,subst_tableAt,subst_stack,subst_rightMap]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((right_dot _ _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    (at_stack false _ _ _ _ _ _ _ hi hj).eqSymm)

#print axioms left_change
#print axioms right_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
