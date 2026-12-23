import IPRADerivations.Algebra.FiniteSeries.PowerCombination
import IPRADerivations.Core.SumReflect

/-! # Evaluating a combination of columns with a common factor

Suppose the weighted evaluation of column b equals A times the bth
term of a coefficient sum. Evaluation of the combined column then gives
A times that sum. The terms may also be supplied in descending order. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reflect_term (u : PTm 2) (k z b : PTm n) :
    Γ ⊢[PRAAx] inst2 (rflBody u) b (pairT k z) ≐ inst2 u (monus k (succ b)) z := by
  rw [inst2_rflBody]
  exact congrInst2 u (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

variable [Coefficients] {f u : PTm 2} {q F R S W m k x z A : PTm n}

/-- Reverse all terms, including the case of an empty sum. -/
theorem fold_reflect (u : PTm 2) (q F k z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSum (rflBody u) q F k (pairT k z) ≐ coeffSum u q F k z := by
  ipra_rcases zero_or_succ k as hz | hs with [hq]
  · ipra_rw [hz,coeff_sum_zero (rflBody u),coeff_sum_zero u] using [subst_coeffSum,subst_pairT]
  · ipra_rw [hs] using [subst_coeffSum,subst_pairT]
    refine fold_reverse _ _ _ _ _ _ _ hq ?_
    ipra_enter [_hb] using [subst_pairT]
    exact (reflect_term _ _ _ _).eqTrans (congrInst2 u (succ_monus_succ _ _) (.eqRefl _))

/-- Move the column weight into the corresponding power term. -/
theorem scalar_power_product_term {g : PTm 2} {a B i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (weight : Γ ⊢[PRAAx] a ≐ inst2 g i z)
    (value : Γ ⊢[PRAAx] B ≐ coeffMul q F R S A (coeffPower q F R S W i)) :
    Γ ⊢[PRAAx] coeffScale q F a B ≐
      coeffMul q F R S A (inst2 (scalarPowerBody g) i (productData q F R S W z)) := by
  ipra_rw [weight,value,scalar_power_body_at,coeff_scalar_right _ _ _ _ _ _ _ hq hF]
    using [subst_coeffScale,subst_coeffMul]

variable [ModularCoefficients]

theorem column_power_product (r : PTm 2) (y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (inst2 r (var 0) (Syn.shift y))
        (scalarPowerSum f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift W) (Syn.shift m) (pairT (var 0) (Syn.shift x))) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
        (inst2 u (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] scalarPowerSum (columnSum f r) q F R S W m (pairT k (pairT x y)) ≐
      coeffMul q F R S A (coeffSum u q F k z) := by
  refine (scalar_power_exchange _ (transposeBody (weightedCell f r)) (weightedCell f r)
    q F R S W m k _ (pairT x y) (pairT x y) hq ?_ ?_).eqTrans ?_
  · ipra_enter [_hi] using [subst_pairT]
    exact column_sum_at _ _ _ _ _ _
  · ipra_enter [_hi,_hj]
    exact transpose_at _ _ _ _
  refine (fold_product _ _ _ _ _ _ _ _ _ _ hq ?_).eqSymm
  ipra_enter [hb] with [hq] using [subst_productData,subst_pairT]
  refine (cols.allOpen.wk.impE hb).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_power_column_at _ _ _ _ _ _ _ _ _).eqSymm
  apply scalar_power_scale _ _ _ _ hq
  ipra_enter [_hi] using [subst_pairT,subst_inst2]
  exact (weighted_cell_at _ _ _ _ _ _).eqSymm

theorem column_power_product_reverse (r : PTm 2) (y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (inst2 r (var 0) (Syn.shift y))
        (scalarPowerSum f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift W) (Syn.shift m) (pairT (var 0) (Syn.shift x))) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
        (inst2 u (monus (Syn.shift k) (succ (var 0))) (Syn.shift z)))) :
    Γ ⊢[PRAAx] scalarPowerSum (columnSum f r) q F R S W m (pairT k (pairT x y)) ≐
      coeffMul q F R S A (coeffSum u q F k z) := by
  refine (column_power_product (u := rflBody u) (z := pairT k z) r y hq ?_).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (fold_reflect u q F k z hq))
  ipra_enter [hb] using [subst_pairT]
  exact (cols.allOpen.wk.impE hb).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (reflect_term _ _ _ _).eqSymm)

#print axioms fold_reflect
#print axioms scalar_power_product_term
#print axioms column_power_product
#print axioms column_power_product_reverse

end LeanProofs.IPRA.Algebra.FiniteSeries
