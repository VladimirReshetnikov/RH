import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAmbientProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixEquality

/-! The two projections agree on the image of the translated
preimage frame. This packages the bounded pointwise calculation
for trace comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadOrthogonalProjector (projector subst_projector)
open SpreadRestrictedTranslate (input subst_input restricted)
open SpreadStackProjector (tableAt subst_tableAt)
open SpreadMatrixTrace (same row subst_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (T : PTm 3) (a v c z f x h g : PTm n)

theorem size_bound (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] le (size T a v c z f x h g) (c*pw (succ z) f) :=
  le_congr (shape_rank T a v c z f x h g hc hz).andE₂ (.eqRefl _) (rank_le_rows _ _ _)

theorem fixed_matrix (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let k := size T a v c z f x h g
    let P := tableAt (restricted T) h v (c*pw z f) y
    let F := basis T a v c z f x h g
    let Q := projector F d k
    let Y := raw T a v c z f x g
    Γ ⊢[PRAAx] same (rightMap P (rightMap Y Q v d d) v v d) (rightMap Y Q v d d) v d := by
  dsimp only
  unfold same
  ipra_enter [hi] with [hc,hz] using [subst_row,subst_raw,subst_basis,subst_size,subst_tableAt,
    subst_input,subst_rightMap,subst_projector]
  unfold row
  ipra_enter [hj] with [hc,hz,hi] using [subst_raw,subst_basis,subst_size,subst_tableAt,
    subst_input,subst_rightMap,subst_projector]
  exact fixed T (Syn.shift (Syn.shift a)) _ _ _ _ (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift h))
    (Syn.shift (Syn.shift g)) _ _ hc hz hi hj

#print axioms fixed_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage
