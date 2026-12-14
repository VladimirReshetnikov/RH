import IPRADerivations.Algebra.FiniteSeries.Convolution

/-! # Truncating a product at a given total order -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_zero_product (g : PTm 2) (q F R S A y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S A (inst2 (prefixBody g) zero (prefixData q F y)) ≐
      coeffMul q F R S A (inst2 g zero y) := by
  have start := (prefix_at (Γ := Γ) g q F y zero).eqTrans
    ((coeff_sum_succ _ _ _ _ _).eqTrans
      (sum_congr _ _ (coeff_sum_zero _ _ _ _) (.eqRefl _)))
  refine (mul_pair_congr q F R S (.eqRefl _) start).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans
    ((sum_congr _ _ (empty_product _ _ _ _ _) (.eqRefl _)).eqTrans
      (zero_add_product _ _ _ _ _ _ hq))

theorem prefix_inner (g : PTm 2) (q F y m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] inst2 (prefixBody g) (monus (succ m) i) v ≐
      coeffAdd q F (inst2 (prefixBody g) (monus m i) v) (inst2 g (monus (succ m) i) y) := by
  intro v
  have e := Common.monus_succ_of_le (Common.le_of_lt_succ hi)
  refine (prefix_at g q F y _).eqTrans ((coeff_sum_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (Prf.eqTrans ?_ (prefix_at g q F y _).eqSymm) (.eqRefl _)
  ipra_rw [e] using [subst_coeffSum]

theorem cross_boundary (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] inst2 (crossBody f (prefixBody g)) m (crossData q F R S x v m) ≐
      inst2 (crossBody f g) m (crossData q F R S x y m) := by
  intro v
  refine (cross_at f (prefixBody g) q F R S x v m m).eqTrans
    (Prf.eqTrans ?_ (cross_at f g q F R S x y m m).eqSymm)
  ipra_rw [monus_self] using [subst_coeffMul,subst_inst2]
  exact prefix_zero_product _ _ _ _ _ _ _ hq

private theorem inner (f g : PTm 2) (q F R S x y m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := prefixData q F y
    let u := crossBody f (prefixBody g)
    Γ ⊢[PRAAx] inst2 u i (crossData q F R S x v (succ m)) ≐
      coeffAdd q F (inst2 u i (crossData q F R S x v m))
        (inst2 (crossBody f g) i (crossData q F R S x y (succ m))) := by
  intro v u
  refine (cross_at f (prefixBody g) q F R S x v _ i).eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl _) (prefix_inner g q F y _ _ hi)).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (cross_at f (prefixBody g) q F R S x v _ i).eqSymm (cross_at f g q F R S x y _ i).eqSymm)

/-- Increasing the bound on i+j adds exactly the next diagonal. -/
theorem triangle_succ (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] cauchy f (prefixBody g) q F R S x v (succ m) ≐
      coeffAdd q F (cauchy f (prefixBody g) q F R S x v m) (cauchy f g q F R S x y (succ m)) := by
  intro v
  let u := crossBody f (prefixBody g)
  let a := crossData q F R S x v m
  let b := crossData q F R S x y (succ m)
  let c := crossData q F R S x v (succ m)
  have inside : Γ ⊢[PRAAx] coeffSum u q F (succ m) c ≐
      coeffAdd q F (coeffSum u q F (succ m) a)
        (coeffSum (crossBody f g) q F (succ m) b) := by
    unfold a b c v u
    refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] with [hq] using [subst_crossData,subst_prefixData]
    exact inner _ _ _ _ _ _ _ _ _ _ hq hi
  refine (coeff_sum_succ u q F (succ m) c).eqTrans ?_
  refine (sum_congr _ _ inside (cross_boundary f g q F R S x y (succ m) hq)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (.eqRefl _) (coeff_sum_succ _ _ _ _ _).eqSymm)

theorem cauchy_zero (f g : PTm 2) (q F R S x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y zero ≐ coeffMul q F R S (inst2 f zero x) (inst2 g zero y) := by
  refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (coeff_sum_zero _ _ _ _) (cross_at f g q F R S x y _ _)).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ hq).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (congrInst2 g (monus_zero _) (.eqRefl _)))

def rowsThrough (f g u : PTm 2) (q F R S x y z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ cauchy f g (Syn.shift q) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift x) (Syn.shift y) (var 0))
omit [Coefficients] in
ipra_subst rowsThrough [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_cauchy]

/-- Given the diagonal identities through m, sum over the triangle
by fixing the left index and taking the inclusive prefix on the right. -/
theorem triangle_sum (f g u : PTm 2) (q F R S x y z m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rowsThrough f g u q F R S x y z m) :
    Γ ⊢[PRAAx] coeffSum u q F (succ m) z ≐
      cauchy f (prefixBody g) q F R S x (prefixData q F y) m := by
  ipra_induct_upto m using [subst_coeffSum,subst_cauchy,subst_prefixData]
  · have hz : Γ ⊢[PRAAx] inst2 u zero z ≐ cauchy f g q F R S x y zero := by
      ipra_specialize h at zero as e using [rowsThrough,subst_inst2,subst_cauchy]
      exact e.impE (Common.one_le_succ _)
    refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (coeff_sum_zero _ _ _ _)
      (hz.eqTrans (cauchy_zero _ _ _ _ _ _ _ _ hq))).eqTrans ?_
    exact (zero_add_product _ _ _ _ _ _ hq).eqTrans
      (((cauchy_zero f (prefixBody g) _ _ _ _ _ _ hq).eqTrans
        (prefix_zero_product _ _ _ _ _ _ _ hq)).eqSymm)
  · ipra_step [ih,hi] with [hq,h] using [subst_coeffSum,subst_cauchy,subst_prefixData,subst_rowsThrough]
    ipra_scope i sh Δ shifting [q,F,R,S,x,y,z]
    have hs : Δ ⊢[PRAAx] inst2 u (succ i) z' ≐ cauchy f g q' F' R' S' x' y' (succ i) := by
      have next : Δ ⊢[PRAAx] lt (succ i) (succ (sh m)) := (succ_monus_succ _ _).eqTrans hi
      ipra_specialize h at (succ i) as hv using [rowsThrough,subst_inst2,subst_cauchy]
      exact hv.impE next
    exact (coeff_sum_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih hs).eqTrans
      (triangle_succ _ _ _ _ _ _ _ _ _ hq).eqSymm)

#print axioms prefix_zero_product
#print axioms prefix_inner
#print axioms cross_boundary
#print axioms triangle_succ
#print axioms cauchy_zero
#print axioms triangle_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
