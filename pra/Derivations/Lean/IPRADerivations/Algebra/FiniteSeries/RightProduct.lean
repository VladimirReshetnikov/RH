import IPRADerivations.Algebra.FiniteSeries.CartesianSums

/-! # Right multiplication of sums of finite coefficient tables -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Adding zero to an arbitrary table can change its code. It does
preserve the result of multiplication. -/
theorem jet_mul_reduce_left (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAdd q F N (jetZero q F N) A) B ≐
      jetMul q F R S N A B :=
  (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans
    ((jet_add_congr _ _ _ (jet_zero_mul _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_zero_add_mul _ _ _ _ _ _ _ hq))

/-- Distribute a fixed right factor without using commutativity. -/
theorem jet_sum_mul_right (f g : PTm 2) (q F R S N B t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift B) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetSum f q F N t x) B ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetMul,subst_jetSum]
  · refine (jet_mul_congr _ _ _ _ _ (jet_sum_zero f q F N x) (.eqRefl B)).eqTrans ?_
    exact (jet_zero_mul q F R S N B).eqTrans (jet_sum_zero g q F N y).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_jetMul,subst_jetSum]
    refine (jet_mul_congr _ _ _ _ _ (jet_sum_succ f _ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi))

#print axioms jet_mul_reduce_left
#print axioms jet_sum_mul_right

end LeanProofs.IPRA.Algebra.FiniteSeries
