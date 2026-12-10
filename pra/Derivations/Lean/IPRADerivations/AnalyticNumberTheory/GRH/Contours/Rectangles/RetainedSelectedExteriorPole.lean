import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

/-! # The exterior bare pole on the original selected and refined rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedExteriorPole

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedExteriorPoleRectangle (poleFold)
open RetainedExteriorPoleTolerance (minDegree minMesh pole_fold_tolerance)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def refinement (H V : PTm n) : PTm n := succ (minMesh H (minDegree H V) V)

theorem refined_coordinates (H V J N M a b : PTm n) :
    let F := refinement H V
    Γ ⊢[PRAAx]
      (meshDenominator (F*N) M ≐ F*meshDenominator N M) ⋏
      (leftNumerator (F*N) M (F*a) ≐ F*leftNumerator N M a) ⋏
      (heightNumerator J (F*N) M b ≐ F*heightNumerator J N M b) :=
  .andI (by unfold meshDenominator; ipra_ring)
    (.andI (by unfold leftNumerator; ipra_ring) (by unfold heightNumerator; ipra_ring))

/-- The literal exterior bare-pole sum meets the requested tolerance
on the same selected rectangle with an explicit integer refinement. -/
theorem selected_pole_fold_tolerance (H J N M a b V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b M)
    (hH : Γ ⊢[PRAAx] le (J+one) H) (hV : Γ ⊢[PRAAx] le one V) :
    let F := refinement H V
    Γ ⊢[PRAAx] distanceBounded
      (poleFold (meshDenominator (F*N) M) (leftNumerator (F*N) M (F*a)) (heightNumerator J (F*N) M b))
      qzero one V := by
  let d := minDegree H V; let F := refinement H V
  let S := meshDenominator (F*N) M; let L := leftNumerator (F*N) M (F*a); let U := heightNumerator J (F*N) M b
  exact pole_fold_tolerance H d S L U V
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7))
      (positive_product _ _ (Common.one_le_succ (minMesh H d V)) hN)) hM)
    (by dsimp only [S, L, meshDenominator, leftNumerator]; ipra_le 𝔞 M * (𝔞 F * sl ha + 13 * 𝔞 F * 𝔞 N))
    (by dsimp only [S, L, meshDenominator, leftNumerator]; ipra_le 4 * 𝔞 F * 𝔞 a * 𝔞 M)
    (by dsimp only [U, S, heightNumerator, meshDenominator]; ipra_le 8 * 𝔞 F * 𝔞 N * (𝔞 M * sl hH + sl hb))
    hV (le_refl d)
    (by dsimp only [S, F, refinement, meshDenominator]
        ipra_le 8 * (𝔞 (minMesh H d V) + 1) * (sl hN * sl hM + sl hN + sl hM) + 7 * 𝔞 (minMesh H d V) + 8)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedExteriorPole
