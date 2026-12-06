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
open ComplexLogarithmRemainder (code eval_im_code eval_re_code re im normSq normSq_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_represents radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical ofGaussian_represents qmul represents_congr)
open GaussianRationalMetric (bounded bounded_to_cleared distanceBounded qsub_canonical qsub_represents)
open GaussianRationalL1 (rawDen rawGaussian)
open RationalSupMetric (denominatorOf numeratorOf)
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

private theorem stored_rounding_at (data : Data) (z : PTm 1) (x : PTm n) :
    let g := withCenterObservation data z
    let F := fact (scalarAt data.arithmetic.horizon x)
    ZT.mk (scalarAt g.centerPos x) (scalarAt g.centerNeg x) = rounded (scalarAt z x) F := by
  intro g F
  dsimp only [g,withCenterObservation,withHarmonicSlope,scalarAt,F]
  change (rounded z (fact data.arithmetic.horizon)).subst (fun _ => x) = _
  simp [subst_rounded,Products.fact]

private theorem rounded_parts_disjoint (Z F : PTm n) (hZ : Γ ⊢[PRAAx] canonical Z) :
    Γ ⊢[PRAAx] ((rounded Z F).pos ≐ zero) ⋎ ((rounded Z F).neg ≐ zero) := by
  let a := numeratorOf (fstT Z)
  let D := denominatorOf (sndT Z)
  let u := a*ZT.ofNat D
  let v := numeratorOf (sndT Z)*ZT.ofNat (denominatorOf (fstT Z))
  let c := re (rawGaussian Z)
  have read := fst_pair (Γ := Γ) (pairT u.pos u.neg) (pairT v.pos v.neg)
  have pos : Γ ⊢[PRAAx] c.pos ≐ a.pos*D :=
    ((congrFst read).eqTrans (fst_pair _ _)).eqTrans
      (by change Γ ⊢[PRAAx] a.pos*D+a.neg*zero ≐ a.pos*D; ipra_ring)
  have neg : Γ ⊢[PRAAx] c.neg ≐ a.neg*D :=
    ((congrSnd read).eqTrans (snd_pair _ _)).eqTrans
      (by change Γ ⊢[PRAAx] a.pos*zero+a.neg*D ≐ a.neg*D; ipra_ring)
  have signs : Γ ⊢[PRAAx] (a.pos ≐ zero) ⋎ (a.neg ≐ zero) := hZ.andE₂.andE₁.andE₂.andE₁
  refine .orE signs ?_ ?_
  · have noPos := pos.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl D)).eqTrans (zero_mul D))
    exact .orI₁ ((congrAp2 quoF ((congrMul (.eqRefl F) noPos).eqTrans (by ipra_ring))
      (.eqRefl (rawDen Z))).eqTrans (quo_zero _))
  · have noNeg := neg.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl D)).eqTrans (zero_mul D))
    exact .orI₂ ((congrAp2 quoF ((congrMul (.eqRefl F) noNeg).eqTrans (by ipra_ring))
      (.eqRefl (rawDen Z))).eqTrans (quo_zero _))

/-- A canonical center has disjoint stored positive and negative
columns. Its norm bound therefore controls their actual unsigned sum. -/
theorem stored_center_columns_bound (data : Data) (z : PTm 1) (x W : PTm n)
    (hZ : Γ ⊢[PRAAx] canonical (scalarAt z x))
    (hNorm : Γ ⊢[PRAAx] bounded (centerSample (withCenterObservation data z) x) W one) :
    let g := withCenterObservation data z
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (scalarAt g.centerPos x+scalarAt g.centerNeg x) (F*W) := by
  intro g F
  let A := scalarAt g.centerPos x
  let B := scalarAt g.centerNeg x
  let u : ZT n := ⟨A,B⟩
  let v := code u (ZT.ofNat zero)
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have signs : Γ ⊢[PRAAx] (A ≐ zero) ⋎ (B ≐ zero) := by
    change Γ ⊢[PRAAx] (u.pos ≐ zero) ⋎ (u.neg ≐ zero)
    rw [show u = rounded (scalarAt z x) F from stored_rounding_at data z x]
    exact rounded_parts_disjoint (scalarAt z x) F hZ
  have representation := represents_congr (signed_readback A B F hF).eqSymm
    (GaussianRootAlgebra.equal_refl v) (.eqRefl F) (ofGaussian_represents v F hF)
  have cleared := bounded_to_cleared _ v F W one hF (le_refl one) representation hNorm
  have square : Γ ⊢[PRAAx] normSq v ≐ (A+B)*(A+B) := by
    refine .orE signs ?_ ?_
    · apply deriveNat
      unfold v
      rw [normSq_code]
      have zeroA := natEq (Prf.hyp0 : (A ≐ zero) :: Γ ⊢[PRAAx] A ≐ zero)
      simp only [u, ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, Q.mk_add, Q.mk_mul, map_add, map_mul] at zeroA ⊢
      rw [zeroA]
      ring
    · apply deriveNat
      unfold v
      rw [normSq_code]
      have zeroB := natEq (Prf.hyp0 : (B ≐ zero) :: Γ ⊢[PRAAx] B ≐ zero)
      simp only [u, ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, Q.mk_add, Q.mk_mul, map_add, map_mul] at zeroB ⊢
      rw [zeroB]
      ring
  have norm : Γ ⊢[PRAAx] le (normSq v) ((F*W)*(F*W)) :=
    le_congr (by ipra_ring) (by ipra_ring) cleared
  exact Common.le_of_sq_le (le_congr square (.eqRefl _) norm)

/-- The original stored center uses the same signed real lattice point
and has the original reciprocal-factorial distance. -/
theorem stored_center_distance (data : Data) (z : PTm 1) (x : PTm n) :
    let g := withCenterObservation data z
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] distanceBounded (centerSample g x) (realProjection (scalarAt z x)) one F := by
  intro g F
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have read : ZT.mk (scalarAt g.centerPos x) (scalarAt g.centerNeg x) = rounded (scalarAt z x) F := stored_rounding_at data z x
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
