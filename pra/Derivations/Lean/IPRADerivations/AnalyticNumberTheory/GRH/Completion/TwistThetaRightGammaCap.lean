import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Bound the right-edge Gamma observation using the original time column
of the first Dirichlet coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (qmul canonical qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open TwistThetaNativeDirichletUnit (coefficient_at_zero)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightRefinement (suffix)
open TwistThetaRightDilatedCommonClock (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first coefficient equals one. Its complete column bounds the same
Gamma observation used in the right product when both errors cost 1/P. -/
theorem cap_from_unit_column (L G C W E T V j r z w B A D P : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le two P)
    (pay : Γ ⊢[PRAAx] le (A*P) D)
    (hL : Γ ⊢[PRAAx] bounded L (num 7) (num 4))
    (grid : Γ ⊢[PRAAx] distanceBounded L
      (qmul (coefficient zero r w B) (compactQuadrature C W E T V j r z r w B)) A D)
    (gamma : Γ ⊢[PRAAx] distanceBounded (compactQuadrature C W E T V j r z r w B) G one P) :
    Γ ⊢[PRAAx] bounded G (num 3) one := by
  let J := compactQuadrature C W E T V j r z r w B
  have hP₁ : Γ ⊢[PRAAx] le one P := le_trans (le_succ_self one) hP
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have canonicalJ : Γ ⊢[PRAAx] canonical J := by
    unfold J compactQuadrature suffix
    exact qmul_canonical _ _
  have read : Γ ⊢[PRAAx] qmul (coefficient zero r w B) J ≐ J :=
    (qmul_congr (coefficient_at_zero r w B) (.eqRefl J)).eqTrans
      ((qmul_commutative qone J).eqTrans (qmul_one_right J canonicalJ))
  have first : Γ ⊢[PRAAx] distanceBounded L J one P := by
    have payment := le_congr (.eqRefl (A*P)) (one_mul D).eqSymm pay
    exact distance_radius_mono _ _ _ _ _ _ hD hP₁ payment
      (distance_congr (.eqRefl L) read (.eqRefl A) (.eqRefl D) grid)
  have forward : Γ ⊢[PRAAx] distanceBounded L G two P := by
    ipra_metric_chain [first, gamma] with [hP₁]
  have backward := distance_symmetric _ _ _ _ hP₁ forward
  have hDen : Γ ⊢[PRAAx] le one (num 4*P) := by ipra_pos with [hP₁]
  have seed : Γ ⊢[PRAAx] bounded L (num 7*P) (num 4*P) :=
    bounded_radius_mono _ _ _ _ _ h4 hDen (le_of_eq_add (d := zero) (by ipra_ring)) hL
  have near : Γ ⊢[PRAAx] distanceBounded G L (two*num 4) (num 4*P) :=
    distance_radius_mono _ _ _ _ _ _ hP₁ hDen (le_of_eq_add (d := zero) (by ipra_ring)) backward
  have payment : Γ ⊢[PRAAx] le ((two*num 4+num 7*P)*one) (num 3*(num 4*P)) := by
    ipra_le! with [hP]
  exact bounded_radius_mono _ _ _ _ _ hDen (le_refl one) payment (norm_from_distance_same hDen near seed)

#print axioms cap_from_unit_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaCap
