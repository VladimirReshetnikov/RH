import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoefficientRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNativeSlope

/-! The actual signed displacement has a common real component and a
cofinal imaginary component controlled by the native half-square-root
snapshots. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementSnapshot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (code scale eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianFourierPhasePoint (native point point_bound)
open GaussianGammaFiniteValueProperness (fraction_equal)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical
  qadd qmul qadd_canonical qadd_represents qmul_represents canonical_unique represents_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale re_add im_add re_mul im_mul re_neg im_neg)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open TerminalVacuumJacobiCoefficient (root)
open TerminalVacuumJacobiCoefficientRate (half_root_close)
open TerminalVacuumJacobiNativeSlope (sign_cases)
open TerminalVacuumJacobiSignedGeometry (displacement displacementNumerator realCoordinate)
open TerminalVacuumJacobiSignedPhaseLinear (signed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def horizontal (N : PTm n) (u v : ZT n) :=
  ofGaussian (code (realCoordinate u v) (ZT.ofNat zero)) (two*N)

def vertical (N : PTm n) (v : ZT n) := ofGaussian (code (ZT.ofNat zero) v) N

/-- The signed displacement factors into two fixed rational
coordinates and the original sampled half-square-root. -/
theorem displacement_read (d h N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] displacement d h N u v ≐ qadd (horizontal N u v)
      (qmul (vertical N v) (radiusPoint (root d h) (two*unit h))) := by
  let U := unit h
  let E := N*(two*U)
  let c := code (realCoordinate u v) (ZT.ofNat zero)
  let w := code (ZT.ofNat zero) v
  let r := radiusNumerator (root d h)
  let z := displacementNumerator d h u v
  let X := horizontal N u v
  let Y := vertical N v
  let Z := radiusPoint (root d h) (two*U)
  have hu := unit_positive (Γ := Γ) h
  have hU := Common.one_le_mul _ _ Common.one_le_two hu
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ hN hU
  have hT := Common.one_le_mul _ _ Common.one_le_two hN
  have x := rescale_to X c (two*N) U E (ofGaussian_represents c (two*N) hT) (by unfold E; ipra_ring)
  have y := qmul_represents Y Z w r N (two*U) hN hU (ofGaussian_represents w N hN) (radius_represents _ _ hU)
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add (scale U c) (ComplexLogarithmRemainder.mul w r)) z := by
    apply equal_of_values
    · simp only [c,w,r,z,displacementNumerator,radiusNumerator,re_add,re_mul,re_scale,eval_re_code,eval_im_code,
        ZT.toZ_mul,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [c,w,r,z,displacementNumerator,radiusNumerator,im_add,im_mul,im_scale,eval_re_code,eval_im_code,
        ZT.toZ_mul,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ z E (ofGaussian_canonical _ _ hE) (qadd_canonical _ _) hE
    (ofGaussian_represents z E hE)
    (represents_congr (.eqRefl _) e (.eqRefl _) (qadd_represents X (qmul Y Z) _ _ E hE x y))

private theorem vertical_bound (N : PTm n) (v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (vertical N v) (zabs v) N := by
  have bound (s : Bool) {Δ : List (Fm PTm n)} (h : Δ ⊢[PRAAx] le one N)
      (sign : Δ ⊢[PRAAx] ZT.eq v (signed s (zabs v))) :
      Δ ⊢[PRAAx] bounded (vertical N v) (zabs v) N := by
    have e : Δ ⊢[PRAAx] equal (code (ZT.ofNat zero) v) (native s (zabs v)) := by
      apply equal_of_values
      · cases s <;> simp [native,axisNumerator,re_neg,eval_re_code,ZT.toZ_ofNat]
      · cases s <;> simp [native,axisNumerator,im_neg,eval_im_code,ZT.toZ_eq sign,signed,ZT.toZ_ofNat,ZT.toZ_neg]
    exact bound_congr (fraction_equal _ _ _ h e).eqSymm (.eqRefl _) (.eqRefl _)
      (point_bound s (zabs v) N (zabs v) N h h (by ipra_le!))
  exact .orE (sign_cases v) (bound false hN.wk Prf.hyp0) (bound true hN.wk Prf.hyp0)

/-- Independent CM snapshots move the physical displacement by only the
vertical coordinate times the certified half-square-root error. -/
theorem snapshot_close (d r s N : PTm n) (u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (displacement d r N u v) (displacement d s N u v)
      (zabs v*(unit r+unit s)) (N*(unit r*unit s)) := by
  let X := horizontal N u v
  let Y := vertical N v
  let P := qmul Y (radiusPoint (root d r) (two*unit r))
  let Q := qmul Y (radiusPoint (root d s) (two*unit s))
  have hK := Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s)
  have dist := distance_mul_left hN hK (vertical_bound N v hN) (half_root_close d r s)
  have common : Γ ⊢[PRAAx] qsub (qadd X P) (qadd X Q) ≐ qsub P Q := by ipra_gauss_eq
  exact distance_congr (displacement_read d r N u v hN).eqSymm
    (displacement_read d s N u v hN).eqSymm (.eqRefl _) (.eqRefl _)
    (bound_congr common.eqSymm (.eqRefl _) (.eqRefl _) dist)

#print axioms displacement_read
#print axioms snapshot_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementSnapshot
