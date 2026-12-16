import IPRADerivations.Algebra.FiniteSeries.AdditiveReduction
import IPRADerivations.Algebra.FiniteSeries.WeightedMap
import IPRADerivations.Algebra.FiniteSeries.ScalarJetProduct

/-! # An additive map commutes with every natural scalar

`scaleFamily f …` asks that `f (a·A) = a·f(A)` for every natural `a`. It is
assumed by `WeightedMap` and its consumers and was concluded nowhere. It
follows from additivity (`additiveReduction`) and the single instance `a = 1`
(`f (1·A) = 1·f(A)`, compatibility with normalization), by induction on `a`
(`scale_family_of_additive`). Scaling by zero uses modular scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_arg_congr (f : PTm 2) (x : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] inst2 f A x ≐ inst2 f B x := by
  ipra_rw [h] using [subst_inst2]

theorem additive_scale_step (f : PTm 2) (Q D p I x a A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (add : Γ ⊢[PRAAx] additiveReduction f Q D p I x) (one1 : Γ ⊢[PRAAx] homScale f Q D p I x one one)
    (ih : Γ ⊢[PRAAx] inst2 f (coeffScale Q D a A) x ≐ coeffScale p I a (inst2 f A x)) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D (succ a) A) x ≐ coeffScale p I (succ a) (inst2 f A x) := by
  have s : Γ ⊢[PRAAx] succ a ≐ a + one := by ipra_ring
  refine (map_arg_congr f x ((scale_scalar_congr Q D A s).eqTrans (scalar_add_vec Q D a one A hQ))).eqTrans ?_
  refine (additive_reduction_at f Q D p I x _ _ add).eqTrans ?_
  refine (sum_congr _ _ ih (coeff_map_scale f Q D p I x one one A one1)).eqTrans ?_
  exact (scalar_add_vec p I a one _ hp).eqSymm.eqTrans (scale_scalar_congr p I _ s.eqSymm)

theorem additive_scale_at (f : PTm 2) (Q D p I x a A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (add : Γ ⊢[PRAAx] additiveReduction f Q D p I x) (one1 : Γ ⊢[PRAAx] homScale f Q D p I x one one) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D a A) x ≐ coeffScale p I a (inst2 f A x) := by
  have base : Γ ⊢[PRAAx] inst2 f (coeffScale Q D zero A) x ≐ coeffScale p I zero (inst2 f A x) :=
    (map_arg_congr f x (scale_by_zero Q D A hQ)).eqTrans (add.andE₁.eqTrans (scale_by_zero p I _ hp).eqSymm)
  ipra_induct a using [subst_inst2,subst_coeffScale]
  · exact base
  · ipra_step [ih] with [base,hQ,hp,add,one1] using
      [subst_inst2,subst_coeffScale,subst_additiveReduction,subst_homScale]
    exact additive_scale_step _ _ _ _ _ _ (var 0) _ hQ hp add one1 ih

theorem additive_hom_scale (f : PTm 2) (Q D p I x a : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (add : Γ ⊢[PRAAx] additiveReduction f Q D p I x) (one1 : Γ ⊢[PRAAx] homScale f Q D p I x one one) :
    Γ ⊢[PRAAx] homScale f Q D p I x a a := by
  unfold homScale
  ipra_enter [] with [hQ,hp,add,one1] using [subst_additiveReduction,subst_homScale]
  exact additive_scale_at _ _ _ _ _ _ _ (var 0) hQ hp add one1

/-- Additivity and compatibility with `1·` give the whole scale family. -/
theorem scale_family_of_additive (f : PTm 2) (Q D p I x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (add : Γ ⊢[PRAAx] additiveReduction f Q D p I x) (one1 : Γ ⊢[PRAAx] homScale f Q D p I x one one) :
    Γ ⊢[PRAAx] scaleFamily f Q D p I x := by
  unfold scaleFamily
  ipra_enter [] with [hQ,hp,add,one1] using [subst_additiveReduction,subst_homScale]
  exact additive_scale_at _ _ _ _ _ _ (var 1) (var 0) hQ hp add one1

/-- A coefficient homomorphism is additive. -/
theorem additive_of_coeff_hom (f : PTm 2) (Q D R S p I r s x : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] additiveReduction f Q D p I x :=
  .andI h.andE₁ h.andE₂.andE₂.andE₁

/-- A coefficient homomorphism compatible with `1·` commutes with every natural scalar. -/
theorem scale_family_of_coeff_hom (f : PTm 2) (Q D R S p I r s x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) (one1 : Γ ⊢[PRAAx] homScale f Q D p I x one one) :
    Γ ⊢[PRAAx] scaleFamily f Q D p I x :=
  scale_family_of_additive f Q D p I x hQ hp (additive_of_coeff_hom f Q D R S p I r s x h) one1

#print axioms scale_family_of_additive
#print axioms additive_of_coeff_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
