import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramProjection
import IPRADerivations.Core.SumOrder

/-! Add the preimage estimates for the individual translates. The
projected mass is read in the same coordinates as the Gram second
moment, with the projected coordinates first and each translate
occupying d consecutive columns. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPreimage

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadGramProjection (squares total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projected (X : Coordinates) (g r d x : PTm n) :=
  ap2 (sumF (offB (pB (squares X)))) d (pairT (g*d) (pairT r x))

ipra_subst projected

def near (X : Coordinates) (q : PTm 2) (G r d A H x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    le (Syn.shift A*Syn.shift H*inst2 q (var 0) (Syn.shift x))
      (projected X (var 0) (Syn.shift r) (Syn.shift d) (Syn.shift x)+Syn.shift d*Syn.shift H))

theorem sum_near (X : Coordinates) (q : PTm 2) (G r d A H x : PTm n)
    (cells : Γ ⊢[PRAAx] near X q G r d A H x) :
    Γ ⊢[PRAAx] le (A*H*ap2 (sumF q) G x) (total X r (G*d) x+G*d*H) := by
  have regroup := (fubini (Γ := Γ) (squares X) r (G*d) x).eqTrans (BlockSum.block_sum _ _ _ _)
  refine le_congr (.eqRefl _) (congrAdd ((one_mul _).eqTrans regroup.eqSymm)
    ((congrMul (.eqRefl H) (sum_const_param G d)).eqTrans (by ipra_ring)))
    (sum_scaled_le_weighted_pair _ _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [hg]
  have h := cells.allOpen.wk.impE hg
  exact le_congr (.eqRefl _) (congrAdd
    ((BlockSum.blk_at _ _ _ _).eqSymm.eqTrans (one_mul _).eqSymm)
    (by simp only [inst2,Syn.subst_var,Matrix.cons_val_one]; exact mul_comm _ _)) h

#print axioms sum_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramPreimage
