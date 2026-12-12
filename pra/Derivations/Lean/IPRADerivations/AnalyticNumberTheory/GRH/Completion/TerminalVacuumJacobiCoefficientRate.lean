import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoefficient
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! Independent clocks for the positive-square-root and pi snapshots
give a cofinal Gaussian coefficient in the original Jacobi window. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficientRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaHalfPiName (nameF observation sample_at grid_coherence)
open GaussianGammaHalfWallisRate (fraction_distance)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiCoefficient (root root_bracket root_range numerator denominator coefficient_at)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem root_cross (d p q : PTm n) :
    Γ ⊢[PRAAx] le (root d p*unit q) (succ (root d q)*unit p) := by
  have lower := (root_bracket (Γ := Γ) d p).andE₁
  have upper := (root_bracket (Γ := Γ) d q).andE₂
  apply Common.le_of_sq_le
  ipra_le (𝔞(unit q))^2*sl lower+(𝔞(unit p))^2*sl upper

/-- Two independent bounded-search observations of half the positive
square root track each other with the dyadic cell uncertainty. -/
theorem half_root_close (d p q : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (root d p) (two*unit p))
      (radiusPoint (root d q) (two*unit q)) (unit p+unit q) (unit p*unit q) := by
  let U := unit p
  let V := unit q
  let D := U*V
  have hU := unit_positive (Γ := Γ) p
  have hV := unit_positive (Γ := Γ) q
  have hP := Common.one_le_mul two U Common.one_le_two hU
  have hQ := Common.one_le_mul two V Common.one_le_two hV
  have a := root_cross (Γ := Γ) d p q
  have b := root_cross (Γ := Γ) d q p
  have left : Γ ⊢[PRAAx] le (D*(root d p*(two*V))) (D*(root d q*(two*U))+(U+V)*(two*U)*(two*V)) := by
    unfold D U V
    ipra_le 2*𝔞(unit p*unit q)*sl a+2*(𝔞(unit p))^2*𝔞(unit q)+4*𝔞(unit p)*(𝔞(unit q))^2
  have right : Γ ⊢[PRAAx] le (D*(root d q*(two*U))) (D*(root d p*(two*V))+(U+V)*(two*V)*(two*U)) := by
    unfold D U V
    ipra_le 2*𝔞(unit p*unit q)*sl b+4*(𝔞(unit p))^2*𝔞(unit q)+2*𝔞(unit p)*(𝔞(unit q))^2
  exact distance_congr
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hP)
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hQ) (.eqRefl _) (.eqRefl _)
    (fraction_distance (root d p) (two*U) (root d q) (two*V) (U+V) D hP hQ
      (Common.one_le_mul _ _ hU hV) left right)

private theorem half_root_bounded (d p : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] bounded (radiusPoint (root d p) (two*unit p)) d one := by
  have hU := unit_positive (Γ := Γ) p
  have hD := Common.one_le_mul two (unit p) Common.one_le_two hU
  have upper := (root_range d p hd).andE₂
  apply bounded_radius_mono _ _ _ _ _ hD (le_refl one) ?_ (radius_bounded _ _ hD)
  ipra_le sl upper+𝔞 d*𝔞(unit p)

private theorem pi_bounded (p x : PTm n) :
    Γ ⊢[PRAAx] bounded (ap2 nameF p x) (num 4) one := by
  have hD := (pi_guard (Γ := Γ) p).andE₁
  exact bound_congr (pi_sample_at p x).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (pi_sample_upper p))
      (radius_bounded _ _ hD))

/-- The actual Gaussian rational product approximations of `π√d/2`
at two snapshots have an explicit common convergence modulus. -/
theorem coefficient_close (d p q x : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (numerator d p) (denominator p))
      (radiusPoint (numerator d q) (denominator q))
      ((unit p+unit q)*d+num 4*(unit p+unit q)) (unit p*unit q) := by
  have hp := unit_positive (Γ := Γ) p
  have hq := unit_positive (Γ := Γ) q
  have pi := distance_congr (Γ := Γ) (sample_at p x).eqSymm (sample_at q x).eqSymm (.eqRefl _) (.eqRefl _)
    (grid_coherence p q)
  have both := product_distance _ _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hp hq) pi
    (half_root_close d p q) (half_root_bounded d p hd) (pi_bounded q x)
  exact distance_congr (coefficient_at d p x).eqSymm (coefficient_at d q x).eqSymm (.eqRefl _) (.eqRefl _) both

#print axioms half_root_close
#print axioms coefficient_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficientRate
