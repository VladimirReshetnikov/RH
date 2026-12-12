import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAmbientPreimage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCancellingColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackProjector

/-! The translated preimage is contained in the old column space.
First fix each translated basis column, then multiply by the dual
frame to obtain the projection identity P Y Q = Y Q. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap subst_pullback)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open SpreadOrthogonalProjector (projector dual)
open SpreadRestrictedTranslate (input subst_input restricted)
open SpreadTranslateStack (shape_stack width)
open SpreadStackProjector (tableAt subst_tableAt)
open SpreadCancellingColumn (negativeColumn negative_of_cancellation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem via_dual (P Y F v d k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      cell (rightMap (Syn.shift P) (rightMap (Syn.shift Y) (Syn.shift F) (Syn.shift v)
        (Syn.shift d) (Syn.shift k)) (Syn.shift v) (Syn.shift v) (Syn.shift k)) (Syn.shift i) (var 0) ≐
      cell (rightMap (Syn.shift Y) (Syn.shift F) (Syn.shift v) (Syn.shift d) (Syn.shift k)) (Syn.shift i) (var 0))) :
    let Q := projector F d k
    Γ ⊢[PRAAx] cell (rightMap P (rightMap Y Q v d d) v v d) i j ≐ cell (rightMap Y Q v d d) i j := by
  intro Q
  let U := dual F d k
  let Z := rightMap P Y v v d
  refine (right_map_assoc_at P Y Q v v d d i j hi hj).eqSymm.eqTrans
    ((right_map_assoc_at Z F U v d k d i j hi hj).eqSymm.eqTrans
      ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
        (Prf.eqTrans ?_ ((right_map_cell (rightMap Y F v d k) U v k d i j hi hj).eqSymm.eqTrans
          (right_map_assoc_at Y F U v d k d i j hi hj)))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,Z,subst_rightMap]
  have e := (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi ht).eqTrans (h.allOpen.wk.impE ht)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

variable (T : PTm 3) (a v c z f x h g i j : PTm n)

theorem fixed_frame (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (size T a v c z f x h g)) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let k := size T a v c z f x h g
    let P := tableAt (restricted T) h v (c*pw z f) y
    let F := basis T a v c z f x h g
    let Y := raw T a v c z f x g
    Γ ⊢[PRAAx] cell (rightMap P (rightMap Y F v d k) v v k) i j ≐ cell (rightMap Y F v d k) i j := by
  intro y d k P F Y
  let A := previous T a v c z f x h
  let M := width h (c*pw z f)
  refine SpreadCancellingColumn.fixed A (rightMap Y F v d k) v M k j (witness T a v c z f x h g j) i
    (shape_stack (restricted T) h v (c*pw z f) y) hi hj ?_
  unfold negativeColumn
  ipra_enter [hr] with [hc,hz,hj] using [A,M,d,k,F,Y,subst_previous,subst_witness,subst_basis,subst_raw,
    subst_size,subst_rightMap,subst_pullback,SpreadTranslateStack.subst_width]
  exact negative_of_cancellation _ _ _ _ _ _ _ _ _ _ hr hj
    (cancellation T (Syn.shift a) _ _ _ (Syn.shift f) (Syn.shift x) (Syn.shift h) (Syn.shift g)
      _ _ hc hz hr hj)

theorem fixed (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (c*pw (succ z) f)) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let k := size T a v c z f x h g
    let P := tableAt (restricted T) h v (c*pw z f) y
    let F := basis T a v c z f x h g
    let Q := projector F d k
    let Y := raw T a v c z f x g
    Γ ⊢[PRAAx] cell (rightMap P (rightMap Y Q v d d) v v d) i j ≐ cell (rightMap Y Q v d d) i j := by
  intro y d k P F Q Y
  refine via_dual P Y F v d k i j hi hj ?_
  ipra_enter [ht] with [hc,hz,hi] using [y,d,k,P,F,Y,subst_raw,subst_basis,subst_size,subst_tableAt,subst_input]
  exact fixed_frame T (Syn.shift a) _ _ _ (Syn.shift f) (Syn.shift x) (Syn.shift h) (Syn.shift g) _ _ hc hz hi ht

#print axioms fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage
