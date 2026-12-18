import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! A primitive recursive precision for evaluating a polynomial at a
nearby point of the same disk. The bound depends on the coefficients,
the radius of the disk and the requested output precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accuracy (C H d : PTm n) := succ (variation C H (length C)) * d

ipra_subst accuracy

theorem accuracy_positive (C H d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (accuracy C H d) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hd

theorem evaluation (C H d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] bounded x H one) (hy : Γ ⊢[PRAAx] bounded y H one)
    (u : Γ ⊢[PRAAx] distanceBounded x y one (accuracy C H d)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C x) (evaluate C y) one d := by
  have h := accuracy_positive C H d hd
  have t := variation_prefix C H x y one _ (length C) hx hy h u (le_refl _)
  have j : Γ ⊢[PRAAx] le (accuracy C H d) (denominator C * accuracy C H d) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (denominator_positive _))
  exact distance_radius_mono _ _ _ _ _ _ h hd (by unfold accuracy; ipra_le sl (zero_le d))
    (distance_radius_mono_den h j t)

#print axioms accuracy_positive
#print axioms evaluation

end LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget
