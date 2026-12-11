import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourDiskCount

/-! Cover the compact zone by fixed disks. Round the ordinate of
each root to the nearest integer. The worst horizontal displacement
is 49/32, so even at a half-integer the distance is below 7/4. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskCover

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq_eval eval_re_code eval_im_code)
open CountedDiskPrincipalNormalizedRoots (normalized)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded bounded_difference_iff distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRationalTravelScaling (inverse)
open GaussianRootAlgebra (re_sub im_sub re_scale im_scale)
open HighStageRootsRegion (canonical_vertex)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedRightCrossingSeparation (rightVertexRow)
open RHContourDiskCount (point)
open RHContourProjection (position)
open RHContourTubeZone (zone)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def round (D v : PTm n) := quo (two*v+D) (two*D)
def row (J r : PTm n) := round (rawDen r) (rightVertexRow (J+num 8) r)

theorem nearest (D v H : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] le (v+two*D) (two*(D*H))) :
    let j := round D v
    Γ ⊢[PRAAx] le j (two*H) ⋏ le (two*D*j) (two*v+D) ⋏ le (two*v) (two*D*j+D) := by
  intro j
  have pos : Γ ⊢[PRAAx] le one (two*D) := by ipra_pos with [hD]
  ipra_rcases div_mod_at (x := two*v+D) (Common.pos_of_one_le pos) as ⟨eq,lt⟩
  have lo : Γ ⊢[PRAAx] le (two*D*j) (two*v+D) := le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)
  exact .andI (Common.mul_cancel_le pos (by ipra_le! with [hv,lo]))
    (.andI lo (by ipra_le! with [eq,lt] using [j,round]))

theorem distance (J D H x v j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (l : Γ ⊢[PRAAx] le (num 15*D) (num 32*x))
    (r : Γ ⊢[PRAAx] le (num 32*x) (num 113*D))
    (d : Γ ⊢[PRAAx] le (two*D*j) (two*v+D)) (u : Γ ⊢[PRAAx] le (two*v) (two*D*j+D)) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J D H x v)
      (centeredVertex J one H (two*one) j) (num 56) (num 32) := by
  have rep := rescale_to (Γ := Γ) _ _ one D D
    (centered_vertex_represents J one H (two*one) j (le_refl _)) (one_mul _)
  refine (bounded_difference_iff _ _ _ _ _ (num 56) (num 32) hD (by ipra_pos)
    (centered_vertex_represents J D H x v hD) rep).iffMpr ?_
  ipra_le sl l * sl r + 256 * sl d * sl u + 479 * 𝔞 D * 𝔞 D using
    simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale, vertexNumerator, eval_re_code, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

theorem hit (J r : PTm n) (hr : Γ ⊢[PRAAx] canonical r) (hz : Γ ⊢[PRAAx] zone J r) :
    Γ ⊢[PRAAx] le (row J r) (two*(J+num 8)) ⋏
      bounded (normalized r (point J (row J r))) (num 14) (num 15) := by
  let D := rawDen r
  let H := J+num 8
  let x := rootAbscissa J r
  let v := rightVertexRow H r
  have hD := raw_den_positive (Γ := Γ) r
  ipra_rcases position J r hz as ⟨lo,down,_⟩
  have vert := canonical_vertex J H r hr lo down
  have re : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+x := eq_add_of_le lo
  have im : Γ ⊢[PRAAx] D*H+imagPositive r ≐ imagNegative r+v := eq_add_of_le down
  unfold zone at hz
  ipra_rcases hz as ⟨a,b,_,c⟩
  ipra_rcases nearest D v H hD (by ipra_le! with [im,c] using [D,H]) as ⟨idx,d,u⟩
  have close := distance J D H x v (row J r) hD
    (by ipra_le! with [re,a] using [D]) (by ipra_le! with [re,b] using [D]) d u
  have near := distance_congr vert (.eqRefl _) (.eqRefl _) (.eqRefl _) close
  have p : Γ ⊢[PRAAx] le one (num 15 : PTm n) := by ipra_pos
  have q : Γ ⊢[PRAAx] le one (num 32 : PTm n) := by ipra_pos
  have norm := bounded_product (inverse (num 15) (num 8)) (qsub r (point J (row J r)))
    (num 8) (num 15) (num 56) (num 32) p q (radius_bounded _ _ p) near
  exact .andI idx (bounded_radius_mono _ (num 8*num 56) (num 15*num 32) (num 14) (num 15) (by ipra_pos) p (by ipra_le!) norm)

#print axioms nearest
#print axioms distance
#print axioms hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskCover
