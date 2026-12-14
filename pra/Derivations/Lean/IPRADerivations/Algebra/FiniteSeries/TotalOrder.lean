import IPRADerivations.Algebra.FiniteSeries.IteratedProducts

/-! # Sum the coefficient identities through a fixed total order -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetRowsThrough (f g u : PTm 2) (q F R S N x y z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 u (var 0) (Syn.shift z) ≐ jetCauchy f g (Syn.shift q) (Syn.shift F)
      (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))
omit [Coefficients] in
ipra_subst jetRowsThrough [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_jetCauchy]

theorem jet_cauchy_zero (f g : PTm 2) (q F R S N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetCauchy f g q F R S N x y zero ≐
      jetMul q F R S N (inst2 f zero x) (inst2 g zero y) := by
  refine (jet_sum_succ _ _ _ _ zero _).eqTrans ?_
  refine (jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _)
    (jet_cross_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (jet_zero_add_mul _ _ _ _ _ _ _ hq).eqTrans
    (jet_mul_congr _ _ _ _ _ (.eqRefl _) (congrInst2 g (monus_zero _) (.eqRefl _)))

theorem jet_triangle_sum (f g u : PTm 2) (q F R S N x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] jetRowsThrough f g u q F R S N x y z m) :
    Γ ⊢[PRAAx] jetSum u q F N (succ m) z ≐
      jetCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m := by
  ipra_induct_upto m using [subst_jetSum,subst_jetCauchy,subst_jetPrefixData]
  · ipra_specialize h at zero as e using [jetRowsThrough,subst_inst2,subst_jetCauchy]
    have p := jet_cauchy_zero (Γ := Γ) f g q F R S N x y hq
    refine (jet_sum_succ _ _ _ _ zero _).eqTrans ?_
    refine (jet_add_congr _ _ _ (jet_sum_zero _ _ _ _ _)
      ((e.impE (Common.one_le_succ _)).eqTrans p)).eqTrans ?_
    exact (jet_zero_add_mul _ _ _ _ _ _ _ hq).eqTrans
      ((jet_tri_zero _ _ _ _ _ _ _ _ _ hq).eqTrans p).eqSymm
  · ipra_step [ih,hi] with [hq,h] using [subst_jetSum,subst_jetCauchy,subst_jetPrefixData,subst_jetRowsThrough]
    ipra_scope i sh Δ
    have next : Δ ⊢[PRAAx] lt (succ i) (succ (sh m)) := (succ_monus_succ _ _).eqTrans hi
    ipra_specialize h at (succ i) as hv using [jetRowsThrough,subst_inst2,subst_jetCauchy]
    exact (jet_sum_succ _ _ _ _ _ _).eqTrans ((jet_add_congr _ _ _ ih (hv.impE next)).eqTrans
      (jet_tri_step _ _ _ _ _ _ _ _ _ _ hq).eqSymm)

#print axioms jet_cauchy_zero
#print axioms jet_triangle_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
