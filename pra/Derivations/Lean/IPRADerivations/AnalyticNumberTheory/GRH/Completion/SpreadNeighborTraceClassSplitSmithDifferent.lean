import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithProjection

/-! For the two conjugate actions X and Y, the product of the two
differences X − Y and Y − X is the scalar 9239. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadMatrixTrace (subst_same read)
open SpreadCodedTraceFamily (omegaMat omegaBarMat omegaMat_sub_id omegaBarBlock omegaBlock
  omegaBarBlock_mul rightMap_kron kron_same_of_same kron_matId matScale_kron_left)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)

open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedTraceFamily (omegaBlock_sq_eq matSub_kron_left)

theorem square_action (W : PTm n) :
    let N := two*W
    Γ ⊢[PRAAx] same (rightMap (omegaMat W) (omegaMat W) N N N)
      (matSub (omegaMat W) (matScale (naturalPoint (num 2310)) (matId N) N N) N N) N N := by
  have h := chain (rightMap_kron (Γ := Γ) omegaBlock (matId W) omegaBlock (matId W) two W)
    (kron_same_of_same omegaBlock_sq_eq (rightMap_id_left _ _ _ (matId_canonical W)))
  have d := chain (matScale_congr (.eqRefl (naturalPoint (num 2310))) (flip (kron_matId (Γ := Γ) two W)))
    (matScale_kron_left (naturalPoint (num 2310)) (matId two) (matId W) two W)
  exact chain h (flip (chain (matSub_congr (same_refl _ _ _) d) (matSub_kron_left _ _ _ two W)))

private theorem disc_cell (x a : PTm n) :
    let u := qmul (naturalPoint (num 2310)) a
    let t := qsub (qsub x u) u
    Γ ⊢[PRAAx] qsub (qsub (qsub x (qsub a x)) t) t ≐ qmul (naturalPoint (num 9239)) a := by
  dsimp only [naturalPoint]
  ipra_gauss_eq

private theorem disc_matrix (X N : PTm n) :
    let I := matId N
    let D := matScale (naturalPoint (num 2310)) I N N
    let S := matSub X (matSub I X N N) N N
    let T := matSub (matSub X D N N) D N N
    Γ ⊢[PRAAx] same (matSub (matSub S T N N) T N N)
      (matScale (naturalPoint (num 9239)) I N N) N N := by
  dsimp only
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_matSub,subst_matScale,subst_matId,
    GaussianRationalNaturalScale.subst_naturalPoint]
  ipra_scope [i,j] sh Δ shifting [X,N]
  let I := matId N'
  let D := matScale (naturalPoint (num 2310)) I N' N'
  let T := matSub (matSub X' D N' N') D N' N'
  have d := matScale_at (naturalPoint (num 2310)) I N' N' i j hi hj
  have sx := (matSub_at X' (matSub I X' N' N') N' N' i j hi hj).eqTrans
    (qsub_congr (.eqRefl _) (matSub_at I X' _ _ _ _ hi hj))
  have tx := (matSub_at (matSub X' D N' N') D N' N' i j hi hj).eqTrans
    (qsub_congr ((matSub_at X' D _ _ _ _ hi hj).eqTrans (qsub_congr (.eqRefl _) d)) d)
  exact (matSub_at _ T _ _ _ _ hi hj).eqTrans
    ((qsub_congr ((matSub_at _ T _ _ _ _ hi hj).eqTrans (qsub_congr sx tx)) tx).eqTrans
      ((disc_cell _ _).eqTrans (matScale_at _ _ _ _ _ _ hi hj).eqSymm))

theorem difference_product (W : PTm n) :
    let N := two*W
    let X := omegaMat W
    let Y := omegaBarMat W
    Γ ⊢[PRAAx] same (rightMap (matSub X Y N N) (matSub Y X N N) N N N)
      (matScale (naturalPoint (num 9239)) (matId N) N N) N N := by
  intro N X Y
  let S := matSub X Y N N
  have t := chain (rightMap_sub_left (Γ := Γ) X Y X N N N)
    (matSub_congr (square_action W) (norm_action W))
  have y := chain (pre S N (flip (omegaMat_sub_id (Γ := Γ) W))) (chain (rightMap_sub_right _ _ _ _ _ _)
    (matSub_congr (rightMap_id_right _ _ _ (matSub_canonical _ _ _ _)) t))
  have u := matSub_congr (same_refl X _ _) (flip (omegaMat_sub_id (Γ := Γ) W))
  exact chain (rightMap_sub_right S Y X N N N)
    (chain (matSub_congr (chain y (matSub_congr u (same_refl _ _ _))) t) (disc_matrix X N))

#print axioms square_action
#print axioms difference_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
