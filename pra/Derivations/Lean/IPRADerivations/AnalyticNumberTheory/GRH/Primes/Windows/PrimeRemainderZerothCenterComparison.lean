import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenteredReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterObservation
import IPRADerivations.Analysis.FiniteOperations.PeriodicGrids.Observations.GaussianSignedObservationReadback

/-! Read the exact stored center as the signed lattice observation on
the original harmonic factorial, and pay its geometric mass. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenterComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data withHarmonicSlope)
open ComplexLogarithmRemainder (code eval_im_code eval_re_code re im)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_represents radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents qmul represents_congr)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical qsub_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootAlgebra (equal_of_values im_sub re_sub)
open GaussianSignedObservationGrid (realPoint rounded subst_rounded)
open GaussianSignedObservationReadback (realProjection rounded_distance)
open PrimeRemainderCenterObservation (withCenterObservation)
open PrimeRemainderZerothCenteredReadback (centerSample)
open PrimeRemainderZerothChargeBounds (constantMass mass_errors)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem signed_readback (A B F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] GaussianRationalMetric.qsub (radiusPoint A F) (radiusPoint B F) ≐
      realPoint (ZT.mk A B) F := by
  let U := code (ZT.mk A B) (ZT.ofNat zero)
  have hEq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (GaussianDominantPairAlgebra.radiusNumerator A)
        (GaussianDominantPairAlgebra.radiusNumerator B)) U := by
    apply equal_of_values
    · rw [re_sub]
      dsimp only [U,GaussianDominantPairAlgebra.radiusNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      rw [ZT.toZ_ofNat,ZT.toZ_ofNat]
      rfl
    · rw [im_sub]
      simp only [U,GaussianDominantPairAlgebra.radiusNumerator,eval_im_code,ZT.toZ_ofNat, Q.mk_zero,map_zero,sub_self]
  have repr := qsub_represents (radiusPoint A F) (radiusPoint B F) _ _ F hF
    (radius_represents A F hF) (radius_represents B F hF)
  exact canonical_unique _ _ U F (qsub_canonical _ _) (ofGaussian_canonical _ _ hF) hF
    (represents_congr (.eqRefl _) hEq (.eqRefl _) repr) (ofGaussian_represents U F hF)

/-- The original stored center uses the same signed real lattice point
and has the original reciprocal-factorial distance. -/
theorem stored_center_distance (data : Data) (z : PTm 1) (x : PTm n) :
    let g := withCenterObservation data z
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] distanceBounded (centerSample g x) (realProjection (scalarAt z x)) one F := by
  intro g F
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have read : ZT.mk (scalarAt g.centerPos x) (scalarAt g.centerNeg x) = rounded (scalarAt z x) F := by
    dsimp only [g,withCenterObservation,withHarmonicSlope,scalarAt,F]
    change (rounded z (fact data.arithmetic.horizon)).subst (fun _ => x) = _
    simp [subst_rounded,Products.fact]
  have center := signed_readback (scalarAt g.centerPos x) (scalarAt g.centerNeg x) F hF
  rw [read] at center
  exact distance_congr center.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (rounded_distance (scalarAt z x) F hF)

/-- Separate the original finite center rounding from the geometric
terminal mass. The named comparison can use any common center observation. -/
theorem center_charge_comparison (data : Data) (C M r v x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*v) (scalarAt data.horizon x))
    (hNorm : Γ ⊢[PRAAx] bounded (centerSample data x) M one)
    (hPay : Γ ⊢[PRAAx] le (M*unit r) (unit v))
    (hC : Γ ⊢[PRAAx] distanceBounded (centerSample data x) C one (unit r)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (centerSample data x) (constantMass data.grid data.horizon x)) C two (unit r) := by
  let A := centerSample data x
  let B := constantMass data.grid data.horizon x
  let U := unit r
  let V := unit v
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have hV : Γ ⊢[PRAAx] le one V := unit_positive v
  have tails := distance_mul_left_one hV hNorm (mass_errors data.grid data.horizon v x hS hH).andE₁
  have near : Γ ⊢[PRAAx] distanceBounded (qmul A B) A one U :=
    distance_radius_mono _ _ _ _ _ _ hV hU (le_congr (.eqRefl _) (one_mul V).eqSymm hPay)
      (distance_congr (.eqRefl _) (qmul_one_right A (qsub_canonical _ _)) (Common.mul_one_right M) (.eqRefl _) tails)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU near hC)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenterComparison
