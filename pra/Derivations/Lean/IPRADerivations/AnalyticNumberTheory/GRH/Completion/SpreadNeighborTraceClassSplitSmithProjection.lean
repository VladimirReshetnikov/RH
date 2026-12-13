import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithAdjunction

/-! For a quadratic action X with conjugate Y = I − X and scalar
norm YX, the difference XF − FY commutes with X. This projects
an arbitrary rational map to the linear part up to a fixed factor. -/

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

def linearPart (X F Y N : PTm n) :=
  matSub (rightMap X F N N N) (rightMap F Y N N N) N N

private theorem balance_cell (a b c : PTm n) :
    Γ ⊢[PRAAx] qsub a (qsub b c) ≐ qsub c (qsub b a) := by
  ipra_gauss_eq

private theorem sub_exchange (A B C N : PTm n) :
    Γ ⊢[PRAAx] same (matSub A (matSub B C N N) N N)
      (matSub C (matSub B A N N) N N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_matSub]
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (qsub_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj)).eqTrans ?_
  exact (balance_cell _ _ _).eqTrans
    ((qsub_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans
      (matSub_at _ _ _ _ _ _ hi hj).eqSymm)

private theorem norm_transfer (hc : Γ ⊢[PRAAx] canonicalCells F N N)
    (v : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matScale c (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (rightMap F (rightMap Y X N N N) N N N)
      (rightMap (rightMap Y X N N N) F N N N) N N := by
  have a := chain (pre F N v) (chain (rightMap_scale_right _ _ _ _ _ _)
    (matScale_congr (.eqRefl c) (rightMap_id_right _ _ _ hc)))
  have b := chain (post F N v) (chain (rightMap_scale_left _ _ _ _ _ _)
    (matScale_congr (.eqRefl c) (rightMap_id_left _ _ _ hc)))
  exact chain a (flip b)

theorem project_commutes (hc : Γ ⊢[PRAAx] canonicalCells F N N)
    (b : Γ ⊢[PRAAx] same (matSub (matId N) X N N) Y N N)
    (v : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matScale c (matId N) N N) N N) :
    Γ ⊢[PRAAx] intertwines X (linearPart X F Y N) X N := by
  let U := rightMap X F N N N
  have hu := rightMap_canonical (Γ := Γ) X F N N N
  have l := chain (flip (assoc X F Y N N N N)) (chain (pre U N (flip b))
    (chain (rightMap_sub_right _ _ _ _ _ _)
      (matSub_congr (rightMap_id_right _ _ _ hu) (same_refl _ _ _))))
  have r := chain (assoc F Y X N N N N) (chain (norm_transfer hc v)
    (chain (assoc Y X F N N N N) (chain (post U N (flip b))
      (chain (rightMap_sub_left _ _ _ _ _ _)
        (matSub_congr (rightMap_id_left _ _ _ hu) (same_refl _ _ _))))))
  exact sameBit_of_same (chain (rightMap_sub_right X U _ N N N)
    (chain (matSub_congr (same_refl _ _ _) l) (chain (sub_exchange _ _ _ _)
      (flip (chain (rightMap_sub_left U _ X N N N) (matSub_congr (same_refl _ _ _) r))))))

theorem norm_action (W : PTm n) :
    let N := two*W
    Γ ⊢[PRAAx] same (rightMap (omegaBarMat W) (omegaMat W) N N N)
      (matScale (naturalPoint (num 2310)) (matId N) N N) N N := by
  have h := chain (rightMap_kron (Γ := Γ) omegaBarBlock (matId W) omegaBlock (matId W) two W)
    (kron_same_of_same omegaBarBlock_mul (rightMap_id_left _ _ _ (matId_canonical W)))
  have d := chain (matScale_congr (.eqRefl (naturalPoint (num 2310))) (flip (kron_matId (Γ := Γ) two W)))
    (matScale_kron_left (naturalPoint (num 2310)) (matId two) (matId W) two W)
  exact chain h (flip d)

#print axioms project_commutes
#print axioms norm_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
