import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeTransfer

/-! Turn relative convergence into absolute convergence of
the native samples. Only the size of the fixed limiting value
is used to set the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeAbsolute

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (canonical qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (f : PR 2) (x t : PTm n) :=
  t+binaryLength ((two+(U f x*one+two))*unit t)

theorem absolute (f g h : PR 2) (x y z t j : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (eq : Γ ⊢[PRAAx] crossEquivalent h (multiplyF f g) z (multiplyData f g x y))
    (late : Γ ⊢[PRAAx] le (precision f x t) j) :
    let k := exponent (multiplyModulus f g x y) j
    (Γ ⊢[PRAAx] canonical (ap2 f k x)) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 g k y) qone one (unit (precision f x t))) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 h j z) (ap2 f j x) one (unit t)) := by
  intro k can near
  let p := precision f x t
  have hu := unit_positive (Γ := Γ) p
  have scale := unit_monotone late
  have edge := distance_radius_mono_den hu scale (cross_diagonal_at j eq)
  have move := distance_radius_mono_den hu scale (point_at_later f x j k hf (le_add_right _ _))
  have read := (multiply_at (Γ := Γ) f g x y j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f k x) (ap2 g k y)))
  have prod := distance_congr read.eqSymm (qmul_one_right _ can) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hu (sample_bound f x k hf) near)
  have paid : Γ ⊢[PRAAx] le ((two+(U f x*one+two))*unit t) (one*unit p) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))
  exact distance_radius_mono _ _ _ _ _ _ hu (unit_positive t) paid
    (distance_triangle_same _ _ _ _ _ _ hu edge (distance_triangle_same _ _ _ _ _ _ hu prod move))

#print axioms absolute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeAbsolute
