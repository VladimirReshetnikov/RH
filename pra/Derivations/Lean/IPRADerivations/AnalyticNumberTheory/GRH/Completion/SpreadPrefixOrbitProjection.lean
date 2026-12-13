import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitPreimage

/-! The stack projector fixes the full translate on the lifted preimage. This compares projections built from the same program at two different widths. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap subst_pullback)
open SpreadAmbientPreimage (via_dual)
open SpreadCancellingColumn (negativeColumn negative_of_cancellation)
open SpreadMatrixTrace (same row subst_row)
open SpreadOrthogonalProjector (projector subst_projector)
open SpreadStackProjector (tableAt subst_tableAt)
open SpreadTranslateStack (stack width preimage shape_stack subst_preimage subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (v d m y h g : PTm n)

theorem fixed_frame (i j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (preimage T h g v m y)) :
    let k := preimage T h g v m y
    let P := tableAt T h v m y
    let F := basis T v d m y h g
    let Y := translate T v d g y
    Γ ⊢[PRAAx] cell (rightMap P (rightMap Y F v d k) v v k) i j ≐ cell (rightMap Y F v d k) i j := by
  intro k P F Y
  refine SpreadCancellingColumn.fixed (stack T h v m y) (rightMap Y F v d k) v (width h m) k j
    (witness T v m y h g j) i (shape_stack _ _ _ _ _) hi hj ?_
  unfold negativeColumn
  ipra_enter [hr] with [hm,hd,hj] using [k,F,Y,subst_preimage,subst_basis,subst_witness,
    subst_translate,subst_rightMap,subst_pullback,subst_stack,subst_width]
  exact negative_of_cancellation _ _ _ _ _ _ _ _ _ _ hr hj
    (cancellation T _ _ _ (Syn.shift y) (Syn.shift h) (Syn.shift g) _ _ hm hd hr hj)

theorem fixed_cell (i j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j d) :
    let P := tableAt T h v m y
    let F := basis T v d m y h g
    let Q := projector F d (preimage T h g v m y)
    let Y := translate T v d g y
    Γ ⊢[PRAAx] cell (rightMap P (rightMap Y Q v d d) v v d) i j ≐ cell (rightMap Y Q v d d) i j := by
  intro P F Q Y
  refine via_dual P Y F v d (preimage T h g v m y) i j hi hj ?_
  ipra_enter [ht] with [hm,hd,hi] using [P,F,Y,subst_preimage,subst_basis,subst_translate,subst_tableAt]
  exact fixed_frame T _ _ _ (Syn.shift y) (Syn.shift h) (Syn.shift g) _ _ hm hd hi ht

theorem fixed_matrix (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d) :
    let P := tableAt T h v m y
    let F := basis T v d m y h g
    let Q := projector F d (preimage T h g v m y)
    let Y := translate T v d g y
    Γ ⊢[PRAAx] same (rightMap P (rightMap Y Q v d d) v v d) (rightMap Y Q v d d) v d := by
  dsimp only
  unfold same
  ipra_enter [hi] with [hm,hd] using [subst_row,subst_preimage,subst_basis,subst_tableAt,
    subst_translate,subst_rightMap,subst_projector]
  unfold row
  ipra_enter [hj] with [hm,hd,hi] using [subst_preimage,subst_basis,subst_tableAt,
    subst_translate,subst_rightMap,subst_projector]
  exact fixed_cell T _ _ _ (Syn.shift (Syn.shift y)) (Syn.shift (Syn.shift h))
    (Syn.shift (Syn.shift g)) _ _ hm hd hi hj

#print axioms fixed_frame
#print axioms fixed_cell
#print axioms fixed_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
