import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithIntertwine

/-! Transport an action across a two-sided inverse, including an
inverse specified only up to a positive integer scalar. -/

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
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

theorem intertwine_same (h : Γ ⊢[PRAAx] same B A N N)
    (a : Γ ⊢[PRAAx] intertwines X A Y N) :
    Γ ⊢[PRAAx] intertwines X B Y N :=
  sameBit_of_same (chain (pre X N h) (chain (same_of_sameBit a) (post Y N (flip h))))

theorem intertwine_inverse (a : Γ ⊢[PRAAx] intertwines X A Y N)
    (l : Γ ⊢[PRAAx] same (rightMap B A N N N) (matId N) N N)
    (r : Γ ⊢[PRAAx] same (rightMap A B N N N) (matId N) N N) :
    Γ ⊢[PRAAx] intertwines Y B X N := by
  have p := chain (flip (rightMap_id_left _ _ _ (rightMap_canonical (Γ := Γ) Y B N N N)))
    (chain (post _ _ (flip l)) (assoc B A _ N N N N))
  have q := chain (flip (assoc A Y B N N N N)) (chain (post B N (flip (same_of_sameBit a)))
    (chain (assoc X A B N N N N) (pre X N r)))
  exact sameBit_of_same (chain p (chain (pre B N q)
    (chain (flip (assoc B X _ N N N N)) (rightMap_id_right _ _ _ (rightMap_canonical _ _ _ _ _)))))

theorem intertwine_scaled_inverse {d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] intertwines X A Y N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (l : Γ ⊢[PRAAx] same (rightMap B A N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (r : Γ ⊢[PRAAx] same (rightMap A B N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] intertwines Y B X N := by
  let z := ofGaussian oneCode d
  have v := qmul_naturalPoint_ofGaussian_oneCode hd
  have u := chain (matScale_mul (Γ := Γ) z (naturalPoint d) (matId N) N N)
    (chain (matScale_congr ((qmul_commutative _ _).eqTrans v) (same_refl _ _ _))
      (matScale_one _ _ _ (matId_canonical _)))
  have e := intertwine_inverse a
    (chain (rightMap_scale_left z B A N N N) (chain (matScale_congr (.eqRefl z) l) u))
    (chain (rightMap_scale_right z A B N N N) (chain (matScale_congr (.eqRefl z) r) u))
  exact intertwine_same (flip (chain (matScale_mul _ _ _ _ _)
    (chain (matScale_congr v (same_refl _ _ _)) (matScale_one _ _ _ b))))
    (intertwine_scale (naturalPoint d) e)

#print axioms intertwine_same
#print axioms intertwine_inverse
#print axioms intertwine_scaled_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
