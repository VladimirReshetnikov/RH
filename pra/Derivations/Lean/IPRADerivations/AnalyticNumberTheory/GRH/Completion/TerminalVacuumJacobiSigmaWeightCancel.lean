import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaIsolated

/-! Cancel a weight close to one in a normalized product.
Only a factor of two is lost in division, uniformly over the
samples. The underlying unweighted sample must be canonical. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightCancel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_near_one)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower inverse_bound)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel (w y B A : PTm n) (hB : Γ ⊢[PRAAx] le two B)
    (can : Γ ⊢[PRAAx] canonical y)
    (near : Γ ⊢[PRAAx] distanceBounded w qone one B)
    (pair : Γ ⊢[PRAAx] distanceBounded (qmul w y) qone A B) :
    Γ ⊢[PRAAx] distanceBounded y qone (two*(A+one)) B := by
  have pos := le_trans Common.one_le_two hB
  have low := lower_near_one w (distance_radius_mono_den Common.one_le_two hB near)
  have inv := inverse_bound w one two (le_refl one) Common.one_le_two low
  have unit := (qmul_commutative (reciprocal w) w).eqTrans
    (reciprocal_identity_of_lower w one two (le_refl one) Common.one_le_two low)
  have eq : Γ ⊢[PRAAx] qmul (reciprocal w) (qmul w y) ≐ y :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr unit (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right y can)))
  have h := distance_triangle_same _ _ _ _ _ _ pos pair (distance_symmetric _ _ _ _ pos near)
  exact distance_congr eq unit (.eqRefl _) (.eqRefl _) (distance_mul_left_one pos inv h)

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightCancel
