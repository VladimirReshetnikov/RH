import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoordinateScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedGeometry

/-! The signed complex difference coordinate and all its physical size
bounds respect common positive rational refinement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_scale)
open ComplexLogarithmRemainder (eval_re_code eval_im_code scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical canonical_unique represents_congr)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiSignedGeometry (displacement displacementNumerator realCoordinate size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coordinate_scale (m : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (realCoordinate (scaled m u) (scaled m v)) (ZT.ofNat m*realCoordinate u v) := by
  apply ZT.derive
  simp only [realCoordinate, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat,
    ZT.toZ_eq (signed_scale (Γ := Γ) m u), ZT.toZ_eq (signed_scale (Γ := Γ) m v)]
  ipra_simps
  ring

theorem size_scale (m : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] size (scaled m u) (scaled m v) ≐ m*size u v := by
  have er := (zabs_congr (ZT.toZ_eq (coordinate_scale (Γ := Γ) m u v))).eqTrans (zabs_scale m (realCoordinate u v))
  have ei := (zabs_congr (ZT.toZ_eq (signed_scale (Γ := Γ) m v))).eqTrans (zabs_scale m v)
  exact (congrAdd er ei).eqTrans (mul_add _ _ _).eqSymm

/-- At the same independent CM snapshot, the exact Gaussian
displacement is unchanged by refining rational coordinates. -/
theorem displacement_scale (d h m N : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] displacement d h (m*N) (scaled m u) (scaled m v) ≐ displacement d h N u v := by
  let z := displacementNumerator d h u v
  let z' := displacementNumerator d h (scaled m u) (scaled m v)
  let D := N*(two*unit h)
  let E := (m*N)*(two*unit h)
  have ht := Common.one_le_mul _ _ Common.one_le_two (unit_positive (Γ := Γ) h)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hN ht
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hN) ht
  have eD : Γ ⊢[PRAAx] D*m ≐ E := by unfold D E; ipra_ring
  have eZ : Γ ⊢[PRAAx] equal z' (scale m z) := by
    apply equal_of_values
    · simp only [z,z',displacementNumerator,re_scale,eval_re_code,ZT.toZ_mul,ZT.toZ_ofNat,
        ZT.toZ_eq (coordinate_scale (Γ := Γ) m u v)]
      ring
    · simp only [z,z',displacementNumerator,im_scale,eval_im_code,ZT.toZ_mul,ZT.toZ_ofNat,
        ZT.toZ_eq (signed_scale (Γ := Γ) m v)]
      ring
  exact canonical_unique _ _ (scale m z) E (ofGaussian_canonical _ _ hE) (ofGaussian_canonical _ _ hD) hE
    (represents_congr (.eqRefl _) eZ (.eqRefl _) (ofGaussian_represents z' E hE))
    (rescale_to _ z D m E (ofGaussian_represents z D hD) eD)

#print axioms size_scale
#print axioms displacement_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiDisplacementScale
