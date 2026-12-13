import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithNormalizer

/-! Use the opposite trace action on the right. The corrected seed
commutes exactly after composition with the neighbor chart, regardless
of how accurately the input seed matched the two forms. -/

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
open SpreadCodedTraceFamily (omegaMat omegaBarMat omegaMat_sub_id)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k V W : PTm n}

def correctSeed (Z F W : PTm n) :=
  let N := two*W
  rightMap (linearPart Z F (omegaBarMat W) N) (normalizer W) N N N

def obstruction (Z F X N : PTm n) :=
  matSub (rightMap Z F N N N) (rightMap F X N N N) N N

theorem correct_marking (F : PTm n)
    (h : Γ ⊢[PRAAx] intertwines (omegaMat W) B Z (two*W)) :
    Γ ⊢[PRAAx] intertwines (omegaMat W)
      (rightMap B (correctSeed Z F W) (two*W) (two*W) (two*W)) (omegaMat W) (two*W) := by
  let N := two*W
  let Y := omegaBarMat W
  have l := chain (flip (assoc B Z F N N N N)) (chain (post F N (flip (same_of_sameBit h)))
    (assoc (omegaMat W) B F N N N N))
  have t := chain (rightMap_sub_right B _ _ N N N) (matSub_congr l (flip (assoc B F Y N N N N)))
  have u := project_commutes (rightMap_canonical (Γ := Γ) B F N N N) (omegaMat_sub_id W)
    (norm_action W)
  exact intertwine_same (flip (assoc B _ (normalizer W) N N N N))
    (intertwine_mul (intertwine_same t u) (normalizer_action W))

open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open SpreadMatrixTrace (read)

private theorem sub_common (a b c : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub a b) (qsub c b) ≐ qsub a c := by
  ipra_gauss_eq

theorem common_subtrahend (A B C N : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matSub A B N N) (matSub C B N N) N N) (matSub A C N N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_matSub]
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (matSub_at _ _ _ _ _ _ hi hj) (matSub_at _ _ _ _ _ _ hi hj)).eqTrans
      ((sub_common _ _ _).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm))

theorem correction_value (Z : PTm n) (hc : Γ ⊢[PRAAx] canonicalCells F (two*W) (two*W)) :
    let N := two*W
    let D := obstruction Z F (omegaMat W) N
    Γ ⊢[PRAAx] same (matSub (correctSeed Z F W) F N N) (rightMap D (normalizer W) N N N) N N := by
  let N := two*W
  let X := omegaMat W
  let Y := omegaBarMat W
  let R := normalizer W
  have u := chain (assoc F (matSub X Y N N) R N N N N)
    (chain (pre F N (normalization W)) (rightMap_id_right _ _ _ hc))
  have h := chain (matSub_congr (same_refl (correctSeed Z F W) N N) (flip u))
    (flip (rightMap_sub_left _ _ R N N N))
  have t := chain (matSub_congr (same_refl (Γ := Γ) (linearPart Z F Y N) N N)
    (rightMap_sub_right F X Y N N N)) (common_subtrahend _ _ _ N)
  exact chain h (post R N t)

#print axioms correct_marking
#print axioms common_subtrahend
#print axioms correction_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
