import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedHorizontalVertexDistance

/-! Exact vertical displacement on a fixed column of the original centered Taylor grid. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalVertexDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open QuadraticRightBoxGrid (centeredVertex)
open PrincipalPoleOrdinateFloor (height)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open ComplexLogarithmRemainder (code normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open GaussianRationalHorner (represents_congr)
open GaussianRationalMetric (distanceBounded qsub_represents bounded_of_cleared)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For any two rows of one column the complex distance is exactly
their natural absolute difference divided by the original mesh. -/
theorem signed_distance (J S H i u v : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H i u) (centeredVertex J S H i v) (height u v) S := by
  let w := centeredVertex J S H i u
  let z := centeredVertex J S H i v
  let a := vertexNumerator J S H i u
  let b := vertexNumerator J S H i v
  let r := code (ZT.ofNat zero) (⟨u,v⟩ : ZT n)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a b) r := by
    apply equal_of_values
    · rw [re_sub]
      dsimp only [a,b,r,vertexNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_sub]
      dsimp only [a,b,r,vertexNumerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have norm : Γ ⊢[PRAAx] normSq r ≐ height u v*height u v := by
    apply deriveNat
    rw [normSq_eval]
    dsimp only [height]
    rw [zabs_sq (⟨u,v⟩ : ZT n)]
    simp only [r,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have diff := represents_congr (.eqRefl _) eq (.eqRefl _) (qsub_represents w z a b S hS
    (centered_vertex_represents J S H i u hS) (centered_vertex_represents J S H i v hS))
  exact bounded_of_cleared _ r S (height u v) S hS hS diff
    (le_congr ((congrMul (.eqRefl _) norm).eqTrans (mul_comm _ _)).eqSymm (.eqRefl _) (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalVertexDistance
