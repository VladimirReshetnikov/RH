import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedQuery

/-! Round inside the shifted seed disk. A small radial contraction
leaves exactly the margin needed for the two coordinate errors. The
resulting vertex is still on the original disk, including when the
query lies on its boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInnerVertex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourShiftedQuery (roundedColumn roundedRow rounded_vertex)
open RHContourShiftedSeed (rightCentre)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shrink (b F v : PTm n) := qmul (radiusPoint (monus b (num 32*F)) b) v

def column (b F v : PTm n) := roundedColumn b F (shrink b F v)
def row (b F v : PTm n) := roundedRow b F (shrink b F v)
def vertex (J b F v : PTm n) := centeredVertex J b one (column b F v) (row b F v)
def offset (J b F v : PTm n) := qsub (vertex J b F v) (rightCentre J F)

private theorem contraction (b F v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le (num 32*F) b)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) :
    Γ ⊢[PRAAx] bounded (shrink b F v) (monus b (num 32*F)) (b*(num 16*F)) ⋏
      distanceBounded v (shrink b F v) two b := by
  have hb' : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb,hF]
  have hD : Γ ⊢[PRAAx] le one (num 16*F) := by ipra_pos with [hF]
  have h := bounded_product _ _ _ _ _ _ hb' hD (radius_bounded (monus b (num 32*F)) b hb') hv
  have q := bounded_product _ _ _ _ _ _ hb' hD (radius_bounded (num 32*F) b hb') hv
  have e : Γ ⊢[PRAAx] qmul (radiusPoint (num 32*F) b) v ≐ qsub v (shrink b F v) := by
    ipra_gauss_eq with [hb',eq_add_of_le hb] using [shrink,radiusPoint,radiusNumerator]
  exact .andI (bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) h)
    (bound_congr e (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ two b (Common.one_le_mul _ _ hb' hD) hb' (by ipra_le!) q))

private theorem recenter (z c u : PTm n) :
    Γ ⊢[PRAAx] qsub z (qadd c u) ≐ qsub (qsub z c) u := by ipra_gauss_eq

theorem inside (J b F v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le (num 32*F) b)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) :
    Γ ⊢[PRAAx] le (two*b) (column b F v) ⋏ le (column b F v) (num 3*b) ⋏
      le (row b F v) (two*b) ⋏ qadd (rightCentre J F) (offset J b F v) ≐ vertex J b F v ⋏
      bounded (offset J b F v) one (num 16*F) ⋏ distanceBounded (offset J b F v) v (num 4) b := by
  let u := shrink b F v
  let w := offset J b F v
  let D := num 16*F
  have hb₂ : Γ ⊢[PRAAx] le two b := by ipra_le! with [hb,hF]
  have hb' := le_trans Common.one_le_two hb₂
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hF] using [D]
  have hB := Common.one_le_mul _ _ hb' hD
  have he := eq_add_of_le hb
  ipra_rcases contraction b F v hF hb hv as ⟨reserve,move⟩
  have hu : Γ ⊢[PRAAx] bounded u one D := bounded_radius_mono _ _ _ _ _ hB hD
    (by ipra_le! with [mul_le_mul_right D (show Γ ⊢[PRAAx] le (monus b (num 32*F)) b by
      ipra_le! with [he])]) reserve
  ipra_rcases rounded_vertex J b F u hF hb₂ hu as ⟨lo,hi,vert,near⟩
  have vz : Γ ⊢[PRAAx] canonical (vertex J b F v) :=
    GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hb')
      (RationalNormalForm.normalize_well_formed _ _ hb')
  have eq : Γ ⊢[PRAAx] qadd (rightCentre J F) w ≐ vertex J b F v := by
    ipra_gauss_eq with [vz] using [w,offset]
  have diff : Γ ⊢[PRAAx] distanceBounded w u two b :=
    bound_congr (recenter (vertex J b F v) (rightCentre J F) u) (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ hb' near)
  have small := norm_from_distance_same hB
    (distance_radius_mono _ _ _ _ (two*D) _ hb' hB (by ipra_le!) diff) reserve
  refine .andI lo (.andI hi (.andI vert (.andI eq (.andI ?_ ?_))))
  · exact bounded_radius_mono _ _ _ _ _ hB hD
      (by ipra_le! with [congrMul he (.eqRefl D)] using [D]) small
  · ipra_metric_chain [diff,distance_symmetric _ _ _ _ hb' move]

#print axioms inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInnerVertex
