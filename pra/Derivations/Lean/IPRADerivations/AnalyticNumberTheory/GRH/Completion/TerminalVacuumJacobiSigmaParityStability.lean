import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityQuotient

/-! Multiplying two rational approximations to fixed Gaussian names costs only the original error numerators and fixed sample bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (f g : PR 2) (x y A B : PTm n) :=
  (multiplyModulus f g x y+one)+(A*U g y+(A+U f x)*B)
ipra_subst cost [GaussianNameArithmetic.subst_multiplyModulus,GaussianNameBounds.subst_U]

theorem near_bound (f : PR 2) (x u A m : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x)
    (h : Γ ⊢[PRAAx] distanceBounded (ap2 f m x) u A (unit m)) :
    Γ ⊢[PRAAx] bounded u (A+U f x) one := by
  have e := distance_radius_mono_den (le_refl one) (unit_positive m) h
  exact norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl _) e)
    (sample_bound f x m hx)

theorem multiply (f g : PR 2) (x y u v A B m : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hu : Γ ⊢[PRAAx] distanceBounded (ap2 f m x) u A (unit m))
    (hv : Γ ⊢[PRAAx] distanceBounded (ap2 g m y) v B (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF f g) m (multiplyData f g x y)) (qmul u v)
      (cost f g x y A B) (unit m) := by
  have h := unit_positive (Γ := Γ) m
  have cmp := product_distance _ _ _ _ _ _ _ _ _ h hu hv (sample_bound g y m hy) (near_bound f x u A m hx hu)
  exact distance_triangle_same _ _ _ _ _ _ h (multiply_sample_error _ _ _ _ m hx hy) cmp

theorem narrow (x y A m j : PTm n)
    (hj : Γ ⊢[PRAAx] le (A+m) j)
    (h : Γ ⊢[PRAAx] distanceBounded x y A (unit j)) :
    Γ ⊢[PRAAx] distanceBounded x y one (unit m) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (TerminalVacuumJacobiSigmaParitySampling.payment A m j hj) h

#print axioms near_bound
#print axioms multiply
#print axioms narrow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityStability
