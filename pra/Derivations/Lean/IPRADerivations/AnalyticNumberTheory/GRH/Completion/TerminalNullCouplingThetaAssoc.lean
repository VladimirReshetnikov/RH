import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriCarry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComm

/-! Associativity of degreewise products of arbitrary coefficient programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cauchy_left_comm (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cauchy f (productBody g h) q F R S x (productData q F R S y z) m ≐
      cauchy g (productBody f h) q F R S y (productData q F R S x z) m := by
  have pos := le_trans Common.one_le_two hq
  exact (cauchy_triangle f g h _ _ _ _ _ _ _ _ pos).eqTrans
    ((triple_transpose f g h _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (cauchy_triangle g f h _ _ _ _ _ _ _ _ pos).eqSymm)

theorem cauchy_assoc (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cauchy (productBody f g) h q F R S (productData q F R S x y) z m ≐
      cauchy f (productBody g h) q F R S x (productData q F R S y z) m := by
  have pos := le_trans Common.one_le_two hq
  refine (cauchy_comm _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (cauchy_left_comm h f g _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [_hi]
    exact .eqRefl _
  · ipra_enter [_hi] with [pos,hF] using [subst_productData]
    exact (product_at h g _ _ _ _ _ _ _).eqTrans
      ((cauchy_comm h g _ _ _ _ _ _ _ pos hF).eqTrans (product_at g h _ _ _ _ _ _ _).eqSymm)

#print axioms cauchy_left_comm
#print axioms cauchy_assoc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
