import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPiece
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchyAdd

/-! Distribute multiplication of finite coefficient tables over addition
in either argument. Every coefficient used lies in the stored prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAdd (sumVector sum_congr)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_jet_add (q F N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 jetEntry i (jetAdd q F N A B) ≐
      sumVector q F (inst2 jetEntry i A) (inst2 jetEntry i B) :=
  (jet_entry _ _).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqTrans
    (sum_congr _ _ (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm))

theorem jet_add_mul (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N A B) C ≐
      jetAdd q F N (jetMul q F R S N A C) (jetMul q F R S N B C) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetAdd,subst_jetAddData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((jet_add_body _ _ _ _ _).eqTrans (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)
      (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm)
  refine cauchy_add _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hm] using [subst_jetAdd]
  exact read_jet_add _ _ _ _ _ _ (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm)

theorem jet_mul_add (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAdd q F N B C) ≐
      jetAdd q F N (jetMul q F R S N A B) (jetMul q F R S N A C) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetAdd,subst_jetAddData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((jet_add_body _ _ _ _ _).eqTrans (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)
      (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm)
  unfold cauchy
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hm,hq] using [subst_crossData,subst_jetAdd]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (sum_congr _ _ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm))
  refine (product_congr _ _ _ (.eqRefl _) (read_jet_add _ _ _ _ _ _ ?_)).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ hq)
  exact lt_of_le_of_lt (Common.monus_le_self _ _) hm

theorem jet_scale_mul (q F R S N a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetScale q F N a A) B ≐ jetScale q F N a (jetMul q F R S N A B) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetScale,subst_jetScaleData,subst_jetMul]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqSymm
  refine cauchy_scale _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hm] using [subst_jetScale]
  have live := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  exact (jet_entry _ _).eqTrans ((jet_scale_at _ _ _ _ _ _ live).eqTrans
    (scalar_right_congr _ _ _ (jet_entry _ _).eqSymm))

#print axioms jet_add_mul
#print axioms jet_mul_add
#print axioms jet_scale_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
