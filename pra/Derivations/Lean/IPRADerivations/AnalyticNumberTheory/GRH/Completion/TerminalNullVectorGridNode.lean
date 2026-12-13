import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridIsolate

/-! An evaluation at the first possible mismatch rules it out. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_node (f g : PTm 2) (p k N x y i : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hi : Γ ⊢[PRAAx] lt i N) (found : Γ ⊢[PRAAx] i ≐ first f g p k N x y)
    (e : Γ ⊢[PRAAx]
      rem (value f N x (pw p (depth k N (succ i)))) (pw p (depth k N zero)) ≐
      rem (value g N y (pw p (depth k N (succ i)))) (pw p (depth k N zero))) :
    Γ ⊢[PRAAx] test f g p k N x y i ≐ one := by
  have step := depth_step k N i hi
  have bound := le_trans step (depth_antitone k N i zero (zero_le _))
  refine eqb_of_eq (cancel_weight (i := i) hp ?_)
  refine Prf.eqTrans (congrAp2 remF (monomial_at f p (depth k N (succ i)) x i).eqSymm (.eqRefl _)) ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (monomial_at g p (depth k N (succ i)) y i) (.eqRefl _))
  refine isolate (monomial f) (monomial g) _ _ N i _ (Common.pos_pw hp _) hi ?_ ?_ (lower hp bound e)
  · ipra_enter [hj] with [hp,found,step] using [subst_first,subst_depth]
    ipra_scope j sh Δ shifting [k,N,p,x,y,i]
    ipra_rw [monomial_at,monomial_at]
    exact rem_mul_right_congr _ (Common.pos_pw hp _)
      (lower hp (le_trans step (depth_antitone _ _ _ _ hj))
        (earlier f g p' k' N' x' y' j (lt_congr (.eqRefl _) found hj)))
  · ipra_enter [hj] with [hp] using [subst_depth]
    ipra_rw [monomial_at,monomial_at]
    exact higher _ _ _ _ _ _ hp hj

#print axioms read_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
