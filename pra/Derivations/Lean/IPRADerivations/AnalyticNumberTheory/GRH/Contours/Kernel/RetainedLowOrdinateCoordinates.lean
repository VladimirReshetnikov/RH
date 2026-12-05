import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterChartAgreement

/-! Rows describing the same ordinate in two differently centered
rectangles give literally the same Gaussian rational and Taylor query. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents_congr)
open RetainedEulerCenterReadback (center)
open RetainedTaylorEvaluationName (data nameF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same centered complex coordinate, in a rectangle of height h. -/
def localRow (S H h j : PTm n) := monus (j+S*h) (S*H)

theorem row_bounds (S H h j : PTm n)
    (lo : Γ ⊢[PRAAx] le (S*H) (j+S*h)) (hi : Γ ⊢[PRAAx] le j (S*H+S*h)) :
    Γ ⊢[PRAAx] (j+S*h ≐ localRow S H h j+S*H) ⋏ le (localRow S H h j) (two*(S*h)) := by
  have e := (eq_add_of_le lo).eqTrans (add_comm _ _)
  have top := Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx]
    (S*H+S*h)+S*h ≐ S*H+two*(S*h)) (add_le_add_right (S*h) hi))
  exact .andI e top

theorem vertex_recenter (J S H h i j k : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (eq : Γ ⊢[PRAAx] j+S*h ≐ k+S*H) :
    Γ ⊢[PRAAx] centeredVertex J S H i j ≐ centeredVertex J S h i k := by
  let P := vertexNumerator J S H i j
  let Q := vertexNumerator J S h i k
  have canon (H j : PTm n) : Γ ⊢[PRAAx] canonical (centeredVertex J S H i j) :=
    canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hS) (RationalNormalForm.normalize_well_formed _ _ hS)
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal P Q := by
    apply equal_of_values
    · dsimp only [P,Q,vertexNumerator]
      rw [eval_re_code,eval_re_code]
    · dsimp only [P,Q,vertexNumerator]
      rw [eval_im_code,eval_im_code]
      exact ZT.toZ_eq (show Γ ⊢[PRAAx] ZT.eq (⟨j,S*H⟩ : ZT n) (⟨k,S*h⟩ : ZT n) from eq)
  exact canonical_unique _ _ Q S (canon H j) (canon h k) hS
    (represents_congr (.eqRefl _) same (.eqRefl _) (centered_vertex_represents J S H i j hS))
    (centered_vertex_represents J S h i k hS)

theorem center_recenter (t q o J S H h j k : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (eq : Γ ⊢[PRAAx] j+S*h ≐ k+S*H) :
    Γ ⊢[PRAAx] center t q o J S H j ≐ center t q o J S h k := by
  have z := vertex_recenter J S H h S j k hS eq
  apply congrAp2 nameF (.eqRefl t)
  ipra_congr (data (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q,.eqRefl o,.eqRefl J,z] using [RetainedTaylorEvaluationName.subst_data]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateCoordinates
