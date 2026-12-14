import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.ScalarMap
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # Two quadratic forms and their linear speed

On the natural grid the norm l² + δm² and the product lm satisfy
the parallelogram law in each direction. The corresponding speed is
l + mα, using the coefficient product for the second term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixedNorm (δ l m : PTm n) := l * l + δ * (m * m)
ipra_subst mixedNorm

def mixedTerm (l m : PTm n) := l * m
ipra_subst mixedTerm

theorem mixed_norm_horizontal (δ l m : PTm n) :
    let N := mixedNorm δ
    Γ ⊢[PRAAx] N (succ (succ l)) m + N l m ≐
      N (succ l) m + N (succ l) m + N one zero + N one zero := by
  dsimp only [mixedNorm]
  ipra_ring

theorem mixed_norm_vertical (δ l m : PTm n) :
    let N := mixedNorm δ
    Γ ⊢[PRAAx] N l (succ (succ m)) + N l m ≐
      N l (succ m) + N l (succ m) + N zero one + N zero one := by
  dsimp only [mixedNorm]
  ipra_ring

theorem mixed_term_horizontal (l m : PTm n) :
    Γ ⊢[PRAAx] mixedTerm (succ (succ l)) m + mixedTerm l m ≐
      mixedTerm (succ l) m + mixedTerm (succ l) m + mixedTerm one zero + mixedTerm one zero := by
  unfold mixedTerm
  ipra_ring

theorem mixed_term_vertical (l m : PTm n) :
    Γ ⊢[PRAAx] mixedTerm l (succ (succ m)) + mixedTerm l m ≐
      mixedTerm l (succ m) + mixedTerm l (succ m) + mixedTerm zero one + mixedTerm zero one := by
  unfold mixedTerm
  ipra_ring

theorem mixed_norm_special (δ : PTm n) :
    Γ ⊢[PRAAx] mixedNorm δ δ one ≐ δ * mixedNorm δ one one := by
  unfold mixedNorm
  ipra_ring

theorem mixed_term_special (δ : PTm n) :
    Γ ⊢[PRAAx] mixedTerm δ one ≐ δ := Common.mul_one_right δ

variable [Coefficients]

def mixedSpeed (q F R S l m α : PTm n) :=
  coeffAdd q F (coeffScalar q F R S l) (coeffMul q F R S (coeffScalar q F R S m) α)
omit [Coefficients] in
ipra_subst mixedSpeed [subst_coeffAdd,subst_coeffScalar,subst_coeffMul]

theorem mixed_speed_fixed (q F R S l m α : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (mixedSpeed q F R S l m α) ≐ mixedSpeed q F R S l m α := by
  refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ ?_ (one_product _ _ _ _ _ _ hq))
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  unfold coeffScalar
  ipra_rw [one_mul] using [subst_coeffScale]

theorem mixed_speed_add_one (q F R S l m α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffAdd q F (mixedSpeed q F R S l m α) (coeffUnit q F R S) ≐
      mixedSpeed q F R S (succ l) m α := by
  have pos := le_trans Common.one_le_two hq
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (add_comm_vec _ _ _ _)).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ pos).eqSymm.eqTrans (sum_congr _ _ ?_ (.eqRefl _))
  exact (sum_congr _ _ (.eqRefl _) (coeff_unit_one _ _ _ _ hq hF hR).eqSymm).eqTrans
    (coeff_scale_succ _ _ _ _ pos).eqSymm

theorem mixed_speed_add_alpha (q F R S l m α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] coeffAdd q F (mixedSpeed q F R S l m α) α ≐
      mixedSpeed q F R S l (succ m) α := by
  have pos := le_trans Common.one_le_two hq
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine .eqSymm ?_
  refine (mul_pair_congr _ _ _ _ (coeff_scale_succ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  exact (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _)
    ((mul_pair_congr _ _ _ _ (coeff_unit_one _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans hα))

variable [ModularCoefficients]

theorem mixed_speed_sub_one (q F R S l m α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffAdd q F (mixedSpeed q F R S (succ l) m α)
      (coeffScale q F (pred q) (coeffUnit q F R S)) ≐ mixedSpeed q F R S l m α := by
  have pos := le_trans Common.one_le_two hq
  exact (coeff_sub_of_add _ _ _ _ _ pos (mixed_speed_fixed _ _ _ _ _ _ _ pos)
    (coeff_unit_one _ _ _ _ hq hF hR) (mixed_speed_add_one _ _ _ _ _ _ _ hq hF hR)).eqSymm

theorem mixed_speed_sub_alpha (q F R S l m α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] coeffAdd q F (mixedSpeed q F R S l (succ m) α)
      (coeffScale q F (pred q) α) ≐ mixedSpeed q F R S l m α := by
  have pos := le_trans Common.one_le_two hq
  have fix := (scalar_right_congr q F one hα.eqSymm).eqTrans ((one_product _ _ _ _ _ _ pos).eqTrans hα)
  exact (coeff_sub_of_add _ _ _ _ _ pos (mixed_speed_fixed _ _ _ _ _ _ _ pos) fix
    (mixed_speed_add_alpha _ _ _ _ _ _ _ hq hF hR hα)).eqSymm

#print axioms mixed_norm_horizontal
#print axioms mixed_norm_vertical
#print axioms mixed_term_horizontal
#print axioms mixed_term_vertical
#print axioms mixed_norm_special
#print axioms mixed_term_special
#print axioms mixed_speed_fixed
#print axioms mixed_speed_add_one
#print axioms mixed_speed_add_alpha
#print axioms mixed_speed_sub_one
#print axioms mixed_speed_sub_alpha

end LeanProofs.IPRA.Algebra.FiniteSeries
