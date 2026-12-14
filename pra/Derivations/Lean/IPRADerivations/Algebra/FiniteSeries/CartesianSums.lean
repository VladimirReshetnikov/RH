import IPRADerivations.Algebra.FiniteSeries.Blocks

/-! # Distributing a product of table sums over a row-major rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_zero_mul (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetZero q F N) A ≐ jetZero q F N := by
  apply sequence_congr_bounded (productBody jetEntry jetEntry) (var 1)
  ipra_enter [hm] using [subst_productData,subst_jetZero,subst_coeffZero]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold cauchy
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hi] with [hm] using [subst_crossData,subst_jetZero]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans (jet_zero_at _ _ _ _ ?_))
    (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  exact lt_of_le_of_lt (Common.le_of_lt_succ hi) hm

/-- Row i lists the products f(i,x) · g(j,y) in increasing order of j. -/
def jetProductRow (f g h : PTm 2) (q F R S N k x y z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      (inst2 f (Syn.shift i) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)) ≐
    inst2 h (Syn.shift i * Syn.shift k + var 0) (Syn.shift z))
omit [Coefficients] in
ipra_subst jetProductRow [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_jetMul]

private theorem row_product (f g h : PTm 2) (q F R S N k x y z i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (row : Γ ⊢[PRAAx] jetProductRow f g h q F R S N k x y z i) :
    Γ ⊢[PRAAx] jetMul q F R S N (inst2 f i x) (jetSum g q F N k y) ≐
      jetSum (offB h) q F N k (pairT (i*k) z) := by
  refine jet_sum_product _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] using [subst_inst2]
  exact (row.allOpen.wk.impE hj).eqTrans (inst2_offB_pair h _ _ _).eqSymm

/-- Flatten the product of two sums to a single sum over ordered pairs.
No nonemptiness or commutativity assumptions are needed. -/
theorem jet_sum_mul_sum (f g h : PTm 2) (q F R S N m k x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetProductRow f g h (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift k) (Syn.shift x) (Syn.shift y) (Syn.shift z) (var 0))) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetSum f q F N m x) (jetSum g q F N k y) ≐
      jetSum h q F N (m*k) z := by
  ipra_induct_upto m using [subst_jetMul,subst_jetSum]
  · ipra_rw [zero_mul] using [subst_jetSum]
    refine (jet_mul_congr _ _ _ _ _ (jet_sum_zero _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (jet_zero_mul _ _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_jetMul,subst_jetSum]
    ipra_rw [succ_mul] using [subst_jetSum]
    refine (jet_mul_congr _ _ _ _ _ (jet_sum_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans
      (Prf.eqTrans ?_ (jet_sum_split _ _ _ _ _ _ _ hq).eqSymm)
    exact jet_add_congr _ _ _ ih (row_product _ _ _ _ _ _ _ _ _ _ _ _ _ hq (rows.allOpen.wk2.impE hi))

#print axioms jet_zero_mul
#print axioms jet_sum_mul_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
