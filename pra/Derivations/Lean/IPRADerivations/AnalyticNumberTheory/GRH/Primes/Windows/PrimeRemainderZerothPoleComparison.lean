import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerPoleCharge

/-! Quantitative comparison of the literal finite harmonic linear charge
with the exact strict-right Euler pole at the first cubic node. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPoleComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radius_multiply radius_numerator_norm radius_represents radiusPoint)
open GaussianEulerBetaProductPascal (inverse_unique)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (distance_mul_left multiply_distance_bound)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderEulerPoleCharge (poleCharge)
open PrimeRemainderZerothChargeBounds (harmonic_slope_payment linearMass mass_errors)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_lower (m d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lower (radiusPoint m d) one d := by
  have sq : Γ ⊢[PRAAx] le one (ComplexLogarithmRemainder.normSq (GaussianDominantPairAlgebra.radiusNumerator m)) :=
    le_congr (one_mul one) (radius_numerator_norm m).eqSymm (Common.mul_le_mul hm hm)
  exact lower_from_representation _ _ d one d hd hd (radius_represents m d hd)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (d*d) sq))

theorem radius_reciprocal (m d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] reciprocal (radiusPoint m d) ≐ radiusPoint d m :=
  inverse_unique _ _ _ (reciprocal_canonical _) (ofGaussian_canonical _ _ hm)
    (reciprocal_identity_of_lower _ one d (le_refl one) hd (radius_lower m d hd hm))
    (inverse_radius d m hd hm)

theorem shifted_reciprocal (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] reciprocal (qadd qone (radiusPoint one b)) ≐ radiusPoint b (succ b) := by
  have expand : Γ ⊢[PRAAx] qadd qone (radiusPoint one b) ≐ radiusPoint (succ b) b :=
    (qadd_congr (diagonal_point b hb).eqSymm (.eqRefl _)).eqTrans
      ((radius_add_same b one b hb).eqTrans (radius_congr (succ_eq_add_one b).eqSymm (.eqRefl _)))
  exact (GaussianNameReciprocal.reciprocal_congr expand).eqTrans
    (radius_reciprocal (succ b) b (Common.one_le_succ b) hb)

/-- The literal zeroth geometric linear charge, with the original
harmonic slope and totient, is close to the exact Euler pole. -/
theorem linear_charge_against_pole (grid : Grid) (horizon : PTm 1) (q M L r v x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*succ (scalarAt grid.denominator x)) L)
    (hH : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*v) (scalarAt horizon x)) :
    let a := scalarAt grid.scale x
    let b := pw a (num 3)
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    (Γ ⊢[PRAAx] le (b*(H+S)*unit r) (S*unit v)) →
    (Γ ⊢[PRAAx] le (b*unit r) (succ S)) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (radiusPoint (harmonicSlope a S M L) (phi q*fact L)) (linearMass grid horizon x))
      (poleCharge q b one) two (unit r)) := by
  intro a b S H hTail hMesh
  let F := fact L
  let Z := harmonicSlope a S M L
  let P := phi q
  let A := radiusPoint one P
  let B := radiusPoint Z F
  let J := radiusPoint S one
  let K := linearMass grid horizon x
  let V := radiusPoint b one
  let T := unit v
  let U := unit r
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have hT : Γ ⊢[PRAAx] le one T := unit_positive v
  have hA : Γ ⊢[PRAAx] bounded A one one :=
    bounded_radius_mono _ _ _ _ _ hP (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul P).eqSymm hP) (radius_bounded one P hP)
  have harmon := harmonic_slope_payment a S M L hS hM hL
  have weight := (mass_errors grid horizon v x hS hH).andE₂
  have fromTail : Γ ⊢[PRAAx] distanceBounded (qmul B K) (qmul B J) one U :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hS hT) hU
      (le_congr (.eqRefl _) (one_mul _).eqSymm hTail)
      (distance_mul_left hS hT harmon.andE₁ weight)
  have sampleExact : Γ ⊢[PRAAx] qmul B J ≐ radiusPoint (S*Z) F :=
    (radius_multiply Z F S one hF (le_refl one)).eqTrans
      (radius_congr (mul_comm Z S) (Common.mul_one_right _))
  have fromSlope : Γ ⊢[PRAAx] distanceBounded (qmul B J) V one U :=
    distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ S) hU
      (le_congr (.eqRefl _) (one_mul _).eqSymm hMesh)
      (distance_congr sampleExact.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) harmon.andE₂)
  have charged := multiply_distance_bound _ _ _ _ _ hU hA (distance_triangle_same _ _ _ _ _ _ hU fromTail fromSlope)
  have stored : Γ ⊢[PRAAx] qmul (radiusPoint Z (P*F)) K ≐ qmul A (qmul B K) :=
    (qmul_congr ((radius_congr (one_mul Z).eqSymm (.eqRefl _)).eqTrans
      (radius_multiply one P Z F hP hF).eqSymm) (.eqRefl _)).eqTrans (qmul_associative A B K)
  have pole : Γ ⊢[PRAAx] poleCharge q b one ≐ qmul A V :=
    (qmul_congr (.eqRefl V) (radius_reciprocal P one hP (le_refl one))).eqTrans (qmul_commutative V A)
  exact distance_congr stored.eqSymm pole.eqSymm (by ipra_ring) (.eqRefl _) charged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothPoleComparison
