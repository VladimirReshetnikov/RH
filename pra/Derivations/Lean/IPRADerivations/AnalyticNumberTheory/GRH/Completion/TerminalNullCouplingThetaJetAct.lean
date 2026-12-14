import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetAssoc
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetConstant

/-! Constant factors can be pulled out of a product of coefficient
tables, and successive actions compose by multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_congr (q F R S N : PTm n) {X Y A B : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ Y) (hA : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetAct q F R S N X A ≐ jetAct q F R S N Y B := by
  ipra_congr (jetAct (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,.eqRefl N,hX,hA]

theorem jet_act_mul (q F R S N X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) B ≐
      jetAct q F R S N X (jetMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_congr q F R S N (jet_const_mul q F R S N X A pos).eqSymm (.eqRefl B)).eqTrans ?_
  exact (jet_mul_assoc q F R S N _ A B hq hF hR).eqTrans (jet_const_mul q F R S N X _ pos)

theorem jet_act_pair (q F R S N X Y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetAct q F R S N Y A) ≐
      jetAct q F R S N (monicMul q F R S X Y) A := by
  apply sequence_congr_bounded jetActBody jetActBody
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetActData,subst_jetAct,subst_monicMul,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,N,X,Y,A]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl X') (jet_act_at q' F' R' S' N' Y' A' i hi)).eqTrans
    (monic_raw_residue_tensor_assoc q' F' R' S' _ _ _ hq hF hR).eqSymm

#print axioms jet_act_congr
#print axioms jet_act_mul
#print axioms jet_act_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
