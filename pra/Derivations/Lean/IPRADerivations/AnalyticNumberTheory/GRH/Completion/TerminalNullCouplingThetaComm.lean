import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy

/-! Commutativity of Cauchy products over the monic residue algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cauchy_comm (f g : PTm 2) (q F R S x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y m ≐ cauchy g f q F R S y x m := by
  unfold cauchy
  refine fold_reverse _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF] using [subst_crossData]
  ipra_scope i sh Δ shifting [q,F,R,S]
  refine (cross_at f g _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_at g f _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [Common.monus_monus_of_le (Common.le_of_lt_succ hi)] using [subst_monicMul,subst_inst2]
  exact monic_raw_product_vector_comm q' F' R' S' _ _ hq hF

#print axioms cauchy_comm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
