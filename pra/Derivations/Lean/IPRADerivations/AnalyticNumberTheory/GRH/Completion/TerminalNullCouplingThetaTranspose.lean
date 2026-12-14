import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaByDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTripleExchange

/-! Transpose the triangle of a three-factor coefficient by reversing each diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exchange_diagonal (f g h : PTm 2) (q F R S x y z m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] diagonalSum (tripleBody f g h) q F (tripleData q F R S x y z m) t ≐
      diagonalSum (tripleBody g f h) q F (tripleData q F R S y x z m) t := by
  unfold diagonalSum
  refine fold_reverse _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_triData,subst_tripleData,pw]
  refine (diagonal_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (diagonal_at _ _ _ _ _ _).eqSymm)
  ipra_rw [Common.monus_monus_of_le (Common.le_of_lt_succ hi)] using [subst_inst2]
  exact triple_exchange f g h _ _ _ _ _ _ _ _ _ _ hq hF hR

theorem triple_transpose (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] triangle (tripleBody f g h) q F (tripleData q F R S x y z m) m ≐
      triangle (tripleBody g f h) q F (tripleData q F R S y x z m) m := by
  refine triangle_by_diagonal _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  unfold diagonalsAgree
  ipra_enter [] with [hq,hF,hR] using [subst_diagonalSum,subst_tripleData,pw]
  exact exchange_diagonal _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms triple_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
