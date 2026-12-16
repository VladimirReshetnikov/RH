import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixEvaluation

/-! # The computed leading blocks evaluate all the orbit pairings -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (pairing dot subst_dot blockImage subst_blockImage evaluations evaluation)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (evaluate subst_evaluate)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes (query subst_query)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d k M x y : PTm n}

theorem evaluation_entry (A B : PTm 2) (s j z t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k d) (cap : Γ ⊢[PRAAx] le (pw q k) M)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) (hy : Γ ⊢[PRAAx] lt y (pw q k)) :
    let w := space q d z
    let v := table A B
    Γ ⊢[PRAAx] evaluate pairing (orbit v primal) (orbit v dual) s
        (request x y k j M (state q d M w) t) ≐
      rem (dot q k y (blockImage (rows (productRows A B)) q k s
        (atPlace j M (state q d M w) t) x)) q :=
  (pair_value A B zero s j _ _ t k hq (lt_of_lt_of_le hx cap) (lt_of_lt_of_le hy cap)).eqTrans
    (product_leading A B s j M z t hq hk hx hy)

theorem product_evaluations (A B : PTm 2) (G j z t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k d) (cap : Γ ⊢[PRAAx] le (pw q k) M)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] evaluations pairing (orbit (table A B) primal) (orbit (table A B) dual)
      (rows (productRows A B)) G q k (atPlace j M (state q d M (space q d z)) t) x := by
  unfold evaluations evaluation
  ipra_enter [_hs,hy] with [hq,hk,cap,hx] using [subst_evaluate,subst_dot,subst_blockImage,
    subst_atPlace,subst_state,subst_space,subst_query,subst_pairT]
  exact evaluation_entry A B (var 1) _ (Syn.shift (Syn.shift z)) _ hq hk cap hx hy

#print axioms product_evaluations

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
