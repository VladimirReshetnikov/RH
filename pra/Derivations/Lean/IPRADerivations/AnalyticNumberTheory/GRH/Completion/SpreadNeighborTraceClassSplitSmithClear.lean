import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithObstruction

/-! One factor p clears either diagonal scaling. Thus two factors
clear the conjugated action, also at intermediate split rank. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianIntegerCell (isIntCell isIntCell_congr isIntCell_qmul isIntCell_qone isIntCell_natural)
open GaussianIntegerCells (integerCells integerCells_congr_same integerCells_rightMap matIntegral_of_integerCells)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qone)
open GaussianPrimeScaling (qmul_naturalPoint_ofGaussian_oneCode)
open RationalPrimeDivisibility (matIntegral)
open SpreadCodedMatrixAlgebra (matScale rightMap_scale_left rightMap_scale_right)
open SpreadMatrixTrace (flip)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit integerCells_scale_diagSplit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y p k : PTm n}

theorem scaled_diag (k N : PTm n)
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint p) X))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint p) Y)) :
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint p) (diagSplit X Y qone k N) N N) N :=
  integerCells_scale_diagSplit k N x y (isIntCell_qmul (isIntCell_natural p) isIntCell_qone)

theorem cleared_bases (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let z := naturalPoint p
    Γ ⊢[PRAAx] integerCells (matScale z (outbound s e p k) N N) N ⋏
      integerCells (matScale z (inbound s e p k) N N) N := by
  have t := integral_frame s e p hk
  have a := isIntCell_natural (Γ := Γ) p
  have b := isIntCell_congr (qmul_naturalPoint_ofGaussian_oneCode hp).eqSymm isIntCell_qone
  have u := scaled_diag k (width s e) (isIntCell_qmul a a) b
  have v := scaled_diag k (width s e) b (isIntCell_qmul a a)
  exact .andI (integerCells_congr_same (flip (rightMap_scale_right _ _ _ _ _ _)) (integerCells_rightMap t.andE₁ u))
    (integerCells_congr_same (flip (rightMap_scale_left _ _ _ _ _ _)) (integerCells_rightMap v t.andE₂.andE₁))

theorem clear_transition (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let z := naturalPoint p
    Γ ⊢[PRAAx] matIntegral p (matScale z (outbound s e p k) N N) N N ⋏
      matIntegral p (matScale z (inbound s e p k) N N) N N := by
  have h := cleared_bases s e (le_trans (le_succ_self one) hp.andE₁) hk
  exact .andI (matIntegral_of_integerCells hp h.andE₁) (matIntegral_of_integerCells hp h.andE₂)

#print axioms scaled_diag
#print axioms cleared_bases
#print axioms clear_transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
