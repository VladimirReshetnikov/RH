import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartZero

/-! Turn a bound on a native difference quotient into a bound
on the normalized quotient. The extra working precision
depends on the reciprocal and the base derivative only. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnitRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianNameRingLaws (oneF one_at multiply_sample_error)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (f g : PR 2) (x y : PTm n) :=
  U f x*(one+two) + ((multiplyModulus f g x y+one)+two)

def precision (f g : PR 2) (x y t : PTm n) :=
  t+binaryLength (cost f g x y*unit t)

private theorem inverse_sample (f g : PR 2) (x y k : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) oneF (multiplyData f g x y) y) :
    Γ ⊢[PRAAx] distanceBounded (qmul (ap2 f k x) (ap2 g k y)) qone
      ((multiplyModulus f g x y+one)+two) (unit k) := by
  have hk := unit_positive (Γ := Γ) k
  have e := distance_symmetric _ _ _ _ hk (multiply_sample_error f g x y k hf hg)
  exact distance_triangle_same _ _ _ _ _ _ hk e
    (distance_congr (.eqRefl _) (one_at k y) (.eqRefl _) (.eqRefl _) (cross_diagonal_at k h))

theorem normalized (f g q : PR 2) (x y z t j : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) oneF (multiplyData f g x y) y)
    (late : Γ ⊢[PRAAx] le (precision f g x y t) j)
    (slope : Γ ⊢[PRAAx] distanceBounded (ap2 q (exponent (multiplyModulus f q x z) j) z)
      (ap2 g (exponent (multiplyModulus f q x z) j) y) (one+two) (unit (precision f g x y t))) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF f q) j (multiplyData f q x z)) qone one (unit t) := by
  let k := exponent (multiplyModulus f q x z) j
  let r := precision f g x y t
  have hr := unit_positive (Γ := Γ) r
  have hk : Γ ⊢[PRAAx] le r k := le_trans late (le_add_right _ _)
  have d := distance_mul_left_one hr (sample_bound f x k hf) slope
  have e := distance_radius_mono_den hr (unit_monotone hk) (inverse_sample f g x y k hf hg h)
  have fit : Γ ⊢[PRAAx] le (cost f g x y*unit t) (one*unit r) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))
  have read := (multiply_at (Γ := Γ) f q x z j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f k x) (ap2 q k z)))
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hr (unit_positive _) fit (distance_triangle_same _ _ _ _ _ _ hr d e))

#print axioms normalized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnitRate
