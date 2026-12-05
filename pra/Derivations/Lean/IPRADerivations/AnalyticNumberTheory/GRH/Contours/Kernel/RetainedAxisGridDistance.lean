import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric

/-! Clear the exact distance to the real-axis query at real part one
using the original report mesh denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisGridDistance

open_ipra
open LeanProofs.IPRA.Analysis
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open ComplexLogarithmRemainder (code normSq scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (represents represents_congr represents_rescale)
open GaussianRationalMetric (distanceBounded qsub_represents bounded_of_cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integer displacement from `(S,S*H)` on the original mesh. -/
def axisDisplacement (S H i j : PTm n) : PTm n := code (⟨i,S⟩ : ZT n) ⟨j,S*H⟩

/-- A squared-radius comparison requiring only the original integer
coordinates. `D` is the inverse radius on the rational grid. -/
def withinAxis (S H i j D : PTm n) : Fm PTm n :=
  le ((D*D)*normSq (axisDisplacement S H i j)) (S*S)

/-- The integer guard pays the actual complex distance to the original
canonical query at `s = 1`. -/
theorem distance_to_axis (J S H i j D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] withinAxis S H i j D) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H i j) (centeredVertex J one zero one zero) one D := by
  let z := centeredVertex J one zero one zero
  let w := centeredVertex J S H i j
  let a := vertexNumerator J S H i j
  let b := scale S (vertexNumerator J one zero one zero)
  let r := axisDisplacement S H i j
  have bz : Γ ⊢[PRAAx] represents z b S :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul _)
      (represents_rescale _ _ _ S (centered_vertex_represents J one zero one zero (le_refl _)))
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a b) r := by
    apply equal_of_values
    · dsimp only [b]
      rw [re_sub,re_scale]
      dsimp only [a,r,axisDisplacement,vertexNumerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · dsimp only [b]
      rw [im_sub,im_scale]
      dsimp only [a,r,axisDisplacement,vertexNumerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have diff := represents_congr (.eqRefl _) same (.eqRefl _) (qsub_represents w z a b S hS
    (centered_vertex_represents J S H i j hS) bz)
  exact bounded_of_cleared _ r S one D hS hD diff (le_congr (.eqRefl _) (by ipra_ring) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisGridDistance
