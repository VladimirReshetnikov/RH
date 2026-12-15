import IPRADerivations.Foundations.WeightedCounts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainWeight
import IPRADerivations.Core.BlockSum

/-! Regroup cell charges along the rows of the table. The resulting
exponent depends only on the direction multi-index. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_charge (C b v w i : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (PTm.pred b)) :
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB expBody) i (pairT b (pairT C (data b v w))) ≐
      entry C i*inst2 (oB table) i (pairT b (data b v w)) := by
  refine (BlockSum.blk_at _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) (oB_at _ _ _ _).eqSymm))
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hb] using [subst_pairT,subst_data,subst_entry,PTm.subst_pred]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((exp_at _ _ _ _ _).eqTrans ?_)
  refine congrMul (entry_congr (.eqRefl _) (BlockSum.qr_block hb hj).andE₁) ?_
  exact ((GaussianRationalFubini.row_entry table _ _ _).eqTrans (table_at _ _ _ _ _)).eqSymm

export LeanProofs.IPRA.Foundations.WeightedCounts (chargeBody charge subst_charge charge_at)

theorem charge_total (C A B a b v w : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ succ (PTm.pred b))
    (h : Γ ⊢[PRAAx] accepts A B a b v w) :
    Γ ⊢[PRAAx] cellSum C b v w (a*b) ≐ charge C A a := by
  refine (BlockSum.block_sum _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi] with [hb] using [subst_pairT,subst_data,PTm.subst_pred]
  refine (row_charge _ _ _ _ _ hb).eqTrans ?_
  have e := h.andE₁.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT,subst_data] at e
  exact (congrMul (.eqRefl _) e.eqSymm).eqTrans (charge_at _ _ _).eqSymm

#print axioms row_charge
#print axioms charge_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
