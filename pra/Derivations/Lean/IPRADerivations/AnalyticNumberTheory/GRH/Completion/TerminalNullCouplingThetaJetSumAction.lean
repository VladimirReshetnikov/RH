import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAction

/-! A fixed scalar and a fixed algebra factor pass through a sum of
coefficient tables when each live summand has the prescribed image. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def summandAction (f g : PTm 2) (q F R S N a A t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
      (jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))
ipra_subst summandAction [subst_jetScale,subst_jetAct,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem action_at (f g : PTm 2) (q F R S N a A t x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] summandAction f g q F R S N a A t x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scalarVector q F a (monicMul q F R S A
      (residueVectorSumFold (jetSlice f) q F t (pairT i x))) ≐
        residueVectorSumFold (jetSlice g) q F t (pairT i y) := by
  refine fold_action (jetSlice f) (jetSlice g) q F R S a A t (pairT i x) (pairT i y) hq ?_
  ipra_enter [hj] with [hi] using [subst_pairT]
  have image := h.allOpen.wk.impE hj
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_slice_at f _ _ _))).eqTrans ?_
  refine .eqTrans ?_ (jet_slice_at g _ _ _).eqSymm
  refine .eqTrans ?_ (entry_congr image (.eqRefl _))
  exact ((jet_scale_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi))).eqSymm

theorem jet_sum_action (f g : PTm 2) (q F R S N a A t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
        (jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
          (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetScale q F N a (jetAct q F R S N A (jetSum f q F N t x)) ≐ jetSum g q F N t y := by
  change Γ ⊢[PRAAx] summandAction f g q F R S N a A t x y at h
  apply sequence_congr_bounded jetScaleBody (jetSumBody g)
  ipra_enter [hi] with [hq,h] using
    [subst_summandAction,subst_jetScaleData,subst_jetSumData,subst_jetAct,subst_jetSum]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_sum_body g _ _ _ _ _).eqSymm)
  refine (scalar_right_congr _ _ _ ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_sum_at f _ _ _ _ _ _ hi)))).eqTrans ?_
  exact action_at f g _ _ _ _ _ _ _ _ _ _ _ hq h hi

#print axioms subst_summandAction
#print axioms jet_sum_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
