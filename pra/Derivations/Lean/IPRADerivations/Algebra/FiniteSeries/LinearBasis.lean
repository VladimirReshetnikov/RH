import IPRADerivations.Algebra.FiniteSeries.LinearRetraction
import IPRADerivations.Algebra.FiniteSeries.MapActionSum
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Testing linearity on a spanning family

For fixed A, the identity j(B f(A)) = j(B) A passes through
natural scalar multiples and sums in B. It is enough to reconstruct B
up to multiplication by one, even when B is an unreduced code. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_mul_congr (f j : PTm 2) (q F R S J r s x y A : PTm n) {B C : PTm n}
    (eq : Γ ⊢[PRAAx] B ≐ C)
    (law : Γ ⊢[PRAAx] linearMul f j q F R S J r s x y C A) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y B A := by
  unfold linearMul at law ⊢
  exact (congrInst2 j (mul_pair_congr _ _ _ _ eq (.eqRefl _)) (.eqRefl _)).eqTrans
    (law.eqTrans (mul_pair_congr _ _ _ _ (congrInst2 j eq.eqSymm (.eqRefl _)) (.eqRefl _)))

theorem linear_mul_scale (f j : PTm 2) (q F R S J r s x y B A a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (scal : Γ ⊢[PRAAx] homNatScale j q J q F y)
    (law : Γ ⊢[PRAAx] linearMul f j q F R S J r s x y B A) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffScale q J a B) A := by
  unfold linearMul at law ⊢
  have h := hom_nat_scale_at j _ _ _ _ _ a scal
  refine (congrInst2 j (coeff_scalar_left _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale _ _ _ _ _ _ _ _ _ h).eqTrans ((scalar_right_congr _ _ _ law).eqTrans ?_)
  exact (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (coeff_map_scale _ _ _ _ _ _ _ _ _ h).eqSymm (.eqRefl _))

theorem linear_mul_of_one (f j : PTm 2) (q F R S J r s x y B A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (scal : Γ ⊢[PRAAx] homNatScale j q J q F y)
    (law : Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffScale q J one B) A) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y B A := by
  unfold linearMul at law ⊢
  refine (congrInst2 j ((coeff_scalar_left _ _ _ _ one _ _ hq).eqTrans
    (one_product _ _ _ _ _ _ hq)).eqSymm (.eqRefl _)).eqTrans (law.eqTrans ?_)
  have h := hom_nat_scale_at j _ _ _ _ _ one scal
  refine (mul_pair_congr _ _ _ _ (coeff_map_scale _ _ _ _ _ _ _ _ _ h) (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans (one_product _ _ _ _ _ _ hq)

theorem linear_mul_add (f j : PTm 2) (q F R S J r s x y B C A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (add : Γ ⊢[PRAAx] coeffAdditive j q J F y)
    (left : Γ ⊢[PRAAx] linearMul f j q F R S J r s x y B A)
    (right : Γ ⊢[PRAAx] linearMul f j q F R S J r s x y C A) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffAdd q J B C) A := by
  unfold linearMul at left right ⊢
  refine (congrInst2 j (add_mul_vec _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  refine (coeff_additive_at _ _ _ _ _ _ _ add).eqTrans ((sum_congr _ _ left right).eqTrans ?_)
  exact (add_mul_vec _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (coeff_additive_at _ _ _ _ _ _ _ add).eqSymm (.eqRefl _))

theorem linear_mul_sum (f j g : PTm 2) (q F R S J r s x y N v A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (add : Γ ⊢[PRAAx] coeffAdditive j q J F y)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      linearMul f j (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y)
        (inst2 g (var 0) (Syn.shift v)) (Syn.shift A))) :
    Γ ⊢[PRAAx] linearMul f j q F R S J r s x y (coeffSum g q J N v) A := by
  ipra_induct_upto N using [subst_linearMul,subst_coeffSum]
  · refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _ (coeff_sum_zero _ _ _ _) ?_
    unfold linearMul
    refine (congrInst2 j (empty_left_product _ _ _ _ _) (.eqRefl _)).eqTrans (add.andE₁.eqTrans ?_)
    exact (empty_left_product _ _ _ _ _).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ add.andE₁.eqSymm (.eqRefl _))
  · ipra_step [ih,hi] with [hq,add] using [subst_coeffAdditive,subst_linearMul,subst_coeffSum]
    refine linear_mul_congr _ _ _ _ _ _ _ _ _ _ _ _ (coeff_sum_succ _ _ _ _ _) ?_
    exact linear_mul_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq add ih (rows.allOpen.wk2.impE hi)

#print axioms linear_mul_congr
#print axioms linear_mul_scale
#print axioms linear_mul_of_one
#print axioms linear_mul_add
#print axioms linear_mul_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
