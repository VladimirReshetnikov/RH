import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Core.SumSplit

/-! # Cutting and regrouping sums of coefficient tables -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem change_length (f : PTm 2) (q F N x : PTm n) {a b : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] jetSum f q F N a x ≐ jetSum f q F N b x := by
  ipra_rw [e] using [subst_jetSum]

theorem jet_sum_split (f : PTm 2) (q F N x M K : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetSum f q F N (M+K) x ≐
      jetAdd q F N (jetSum f q F N M x) (jetSum (offB f) q F N K (pairT M x)) := by
  ipra_induct K using [subst_jetSum,subst_jetAdd]
  · refine (change_length _ _ _ _ _ (add_zero _)).eqTrans (Prf.eqSymm ?_)
    exact (jet_add_congr _ _ _ (.eqRefl _) (jet_sum_zero _ _ _ _ _)).eqTrans
      (jet_add_zero_sum _ _ _ _ _ _ hq)
  · ipra_step [ih] with [hq] using [subst_jetSum,subst_jetAdd]
    ipra_scope k sh Δ shifting [q,F,N,M,x]
    have tail := (jet_sum_succ (Γ := Δ) (offB f) q' F' N' k (pairT M' x')).eqTrans
      (jet_add_congr _ _ _ (.eqRefl _) (inst2_offB_pair f k M' x'))
    refine (change_length _ _ _ _ _ (add_succ _ _)).eqTrans ((jet_sum_succ _ _ _ _ _ _).eqTrans ?_)
    exact (jet_add_congr _ _ _ ih (.eqRefl _)).eqTrans
      ((jet_add_assoc _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _ (.eqRefl _) tail.eqSymm))

/-- Read a sum of length W*m in m consecutive blocks of width W.
Each block can be identified directly with its target summand. -/
theorem jet_sum_blocks (f g : PTm 2) (q F N W m x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSum (offB f) (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift W)
        (pairT (Syn.shift W * var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetSum f q F N (W*m) x ≐ jetSum g q F N m y := by
  ipra_induct_upto m using [subst_jetSum]
  · refine (change_length _ _ _ _ _ (mul_zero _)).eqTrans ?_
    exact (jet_sum_zero _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_jetSum]
    refine (change_length _ _ _ _ _ (mul_succ _ _)).eqTrans ?_
    refine (jet_sum_split _ _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_sum_succ _ _ _ _ _ _).eqSymm)
    exact jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)

#print axioms jet_sum_split
#print axioms jet_sum_blocks

end LeanProofs.IPRA.Algebra.FiniteSeries
