import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightCancel

/-! Recover a rate for an unweighted quotient from the rates of
a product and its weight. The clock shift needed by multiplication
is absorbed by regularity of the unweighted quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at point_at_later)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono_den
  distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiSigmaWeightCancel (cancel)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

def working (t : PTm n) := binaryLength ((two+two*(two+one+one))*unit t)

theorem transfer (f g q : PR 2) (x y z t j : PTm n)
    (hg : Γ ⊢[PRAAx] pointCN g y)
    (eq : Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) q (multiplyData f g x y) z)
    (late : Γ ⊢[PRAAx] le (working t) j)
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 q j z) qone one (unit (working t))) :
    let k := exponent (multiplyModulus f g x y) j
    (Γ ⊢[PRAAx] canonical (ap2 g k y)) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 f k x) qone one (unit (working t))) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 g j y) qone one (unit t)) := by
  intro k can weight
  let U := unit (working t)
  have hjk : Γ ⊢[PRAAx] le j k := le_add_right _ _
  have hU := unit_positive (Γ := Γ) (working t)
  have fit : Γ ⊢[PRAAx] le ((two+two*(two+one+one))*unit t) U := (binary_length_correct _).andE₁
  have floor : Γ ⊢[PRAAx] le two U :=
    le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*one ≐ two) (.eqRefl _) (Common.mul_le_mul (le_add_right _ _) (unit_positive t))) fit
  have late_sample := distance_radius_mono_den hU (unit_monotone late)
    (point_at_later g y j k hg hjk)
  have read := (multiply_at (Γ := Γ) f g x y j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f k x) (ap2 g k y)))
  have h := distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hU (unit_monotone late) (cross_diagonal_at j eq))
  have unweighted := cancel _ _ _ _ floor can weight (distance_triangle_same _ _ _ _ _ _ hU h near)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm fit)
    (distance_triangle_same _ _ _ _ _ _ hU (distance_symmetric _ _ _ _ hU late_sample) unweighted)

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightTransfer
