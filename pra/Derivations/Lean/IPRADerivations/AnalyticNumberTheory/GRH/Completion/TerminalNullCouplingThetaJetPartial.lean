import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetRow

/-! Track the unpaired contribution of the final cell in each partial coefficient-table row. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rotate (q F N a b c d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let add := jetAdd q F N
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b d)) c := by
  refine (jet_add_congr _ _ _ (.eqRefl _) (jet_add_comm q F N c d)).eqTrans ?_
  exact (jet_add_assoc _ _ _ _ _ _ hq).eqSymm.eqTrans
    (jet_add_congr _ _ _ (jet_add_assoc _ _ _ _ _ _ hq) (.eqRefl _))

/-- At a partial row the next multiplication leaves exactly one
unpaired term, the contribution of A from the last cell. -/
theorem jet_partial_row (q F R S N A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetRow q F R S N A B m (succ i)) (jetAdd q F N A B) ≐
      jetAdd q F N (jetRow q F R S N A B (succ m) (succ i))
        (jetMul q F R S N (jetCell q F R S N A B m i) A) := by
  ipra_induct_upto i using [subst_jetMul,subst_jetAdd,subst_jetRow,subst_jetCell]
  · have pos := le_trans Common.one_le_two hq
    refine (jet_mul_congr q F R S N (jet_row_one _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    refine (jet_mul_add q F R S N _ _ _ pos).eqTrans ((jet_add_comm _ _ _ _ _).eqTrans ?_)
    exact jet_add_congr _ _ _ ((jet_pascal_first q F R S N A B m hq hF hR).eqSymm.eqTrans
      (jet_row_one _ _ _ _ _ _ _ _ pos).eqSymm) (.eqRefl _)
  · ipra_step [ih,hj] with [hq,hF,hR,hi] using [subst_jetMul,subst_jetAdd,subst_jetRow,subst_jetCell]
    ipra_scope j sh Δ shifting [q,F,R,S,N,A,B,m]
    have pos := le_trans Common.one_le_two hq
    have e := jet_pascal q' F' R' S' N' A' B' m' j hq hF hR (lt_of_lt_of_le hj hi)
    refine (jet_mul_congr q' F' R' S' N' (jet_row_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_mul q' F' R' S' N' _ _ _ pos).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (jet_mul_add q' F' R' S' N' _ _ _ pos)).eqTrans ?_
    refine (rotate _ _ _ _ _ _ _ pos).eqTrans ?_
    exact jet_add_congr _ _ _ ((jet_add_congr _ _ _ (.eqRefl _) e.eqSymm).eqTrans
      (jet_row_succ _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

#print axioms jet_partial_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
