import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerRawHeadTransfer

/-! One Euler cutoff for every positive integer R. On the entire strip
Re(s)≥1+1/R its positive and negative rectangles cover the retained
hyperbola, its tail is small, and its finite pole correction is small.
The remaining report precision test depends only on R. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerReportBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GaussianDyadicHyperbolaTail (threshold highScale lowScale split)
open GaussianRationalHorner (positive_product)
open PrincipalEulerHeadFloor (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Denominator for each of the two errors relative to the Euler head floor. -/
def scale (R : PTm n) : PTm n := num 4*denominator R

def errorCost (R : PTm n) : PTm n := ((two*(two*unit R))+two*R)*scale R

def stage (R : PTm n) : PTm n := (highScale R two two+lowScale R two two)+binaryLength (errorCost R)

def length (R : PTm n) : PTm n := cutoff R (stage R)

def clockCost (R : PTm n) : PTm n := (length R*num 3)*scale R

/-- The report's mesh exponent must cover the cutoff, the root-clock error
and the bit precision for finite Möbius inversion. -/
def bits (R : PTm n) : PTm n :=
  (stage R*R+binaryLength (clockCost R))+PrincipalMobiusCutoffInverse.precision (length R) (num 8)

theorem denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (denominator R) := by
  have h := le_trans (Common.one_le_two (Γ := Γ)) (le_add_right two (two*(two*unit R)))
  exact positive_product _ _ (Common.one_le_succ _) (positive_product _ _ (Common.one_le_succ _) h)

theorem rectangle (R : PTm n) : Γ ⊢[PRAAx] le (threshold R two two) (length R) := by
  let h := highScale R two two
  let k := lowScale R two two
  have product : Γ ⊢[PRAAx] threshold R two two ≐ unit ((h+k)*R) :=
    (pw_add two (h*R) (k*R)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  exact le_congr product.eqSymm (.eqRefl _) (unit_monotone (mul_le_mul_right R (le_add_right (h+k) _)))

theorem raw_tail_budget (R : PTm n) :
    Γ ⊢[PRAAx] le ((two*(two*unit R))*scale R) (unit (stage R)) := by
  have cap := mul_le_mul_right (Γ := Γ) (scale R) (le_add_right (two*(two*unit R)) (two*R))
  exact le_trans cap (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))

theorem correction_budget (R : PTm n) :
    Γ ⊢[PRAAx] le (num 4*(R*(two*denominator R))) (unit (stage R)) := by
  have cap := mul_le_mul_right (Γ := Γ) (scale R) (le_add_left (two*R) (two*(two*unit R)))
  have paid : Γ ⊢[PRAAx] le (num 4*(R*(two*denominator R))) (errorCost R) :=
    le_congr (by unfold scale; ipra_ring) (.eqRefl _) cap
  exact le_trans paid (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))

theorem length_bits (R : PTm n) : Γ ⊢[PRAAx] le (stage R*R) (bits R) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem phase_bits (R : PTm n) :
    Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision (length R) (num 8)) (bits R) :=
  le_add_left _ _

theorem root_bits (R : PTm n) : Γ ⊢[PRAAx] le (clockCost R) (unit (bits R)) :=
  le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_left _ _) (le_add_right _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerReportBudget
