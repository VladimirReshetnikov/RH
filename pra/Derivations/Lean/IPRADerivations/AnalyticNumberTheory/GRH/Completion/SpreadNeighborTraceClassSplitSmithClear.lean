import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithObstruction

/-! One factor p clears either diagonal scaling. Thus two factors
clear the conjugated action, also at intermediate split rank. -/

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
open SpreadNeighborSplitChart (halfRank progression tower_room above_disc)
open SpreadNeighborSplitWeak (width modulus seed change_chart)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTraceFamily (omegaMat)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit diagSplit_at splitDiagEntry_eq
  splitDiagEntry_ne splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qmul ofGaussian subst_qmul)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant (isIntCell subst_isIntCell integerCells integerRow
  isIntCell_congr isIntCell_qmul isIntCell_qzero isIntCell_qone isIntCell_natural)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

theorem scaled_diag (k N : PTm n)
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint p) X))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint p) Y)) :
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint p) (diagSplit X Y qone k N) N N) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [x,y] using [subst_matScale,subst_diagSplit,subst_naturalPoint,
    subst_qone,subst_isIntCell,subst_qmul]
  let w := Syn.shift (Syn.shift k)
  let u := Syn.shift (Syn.shift p)
  refine isIntCell_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm ?_
  refine isIntCell_congr (qmul_congr (.eqRefl _) (diagSplit_at _ _ _ _ _ _ _ hi hj)).eqSymm ?_
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · refine isIntCell_congr (qmul_congr (.eqRefl _)
      (splitDiagEntry_eq _ _ _ _ _ _ Prf.hyp0)).eqSymm ?_
    refine .orE (lt_or_le (var 1) w) ?_ (.orE (lt_or_le (var 1) (w+w)) ?_ ?_)
    · exact isIntCell_congr (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqSymm x.wk.wk
    · exact isIntCell_congr (qmul_congr (.eqRefl _)
        (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqSymm y.wk.wk.wk
    · exact isIntCell_congr (qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqSymm
        (isIntCell_qmul (isIntCell_natural u) isIntCell_qone)
  · exact isIntCell_congr (qmul_congr (.eqRefl _) (splitDiagEntry_ne _ _ _ _ _ _ Prf.hyp0)).eqSymm
      (isIntCell_qmul (isIntCell_natural u) isIntCell_qzero)

theorem clear_transition (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let z := naturalPoint p
    Γ ⊢[PRAAx] matIntegral p (matScale z (outbound s e p k) N N) N N ⋏
      matIntegral p (matScale z (inbound s e p k) N N) N N := by
  have t := integral_frame s e p hk
  have a := isIntCell_natural (Γ := Γ) p
  have b := isIntCell_congr (qmul_naturalPoint_ofGaussian_oneCode
    (le_trans (le_succ_self one) hp.andE₁)).eqSymm isIntCell_qone
  have u := matIntegral_of_integerCells hp (scaled_diag k (width s e) (isIntCell_qmul a a) b)
  have v := matIntegral_of_integerCells hp (scaled_diag k (width s e) b (isIntCell_qmul a a))
  exact .andI (matDivisible_of_same (flip (rightMap_scale_right _ _ _ _ _ _))
    (matIntegral_rightMap hp (matIntegral_of_integerCells hp t.andE₁) u))
    (matDivisible_of_same (flip (rightMap_scale_left _ _ _ _ _ _))
      (matIntegral_rightMap hp v (matIntegral_of_integerCells hp t.andE₂.andE₁)))

#print axioms scaled_diag
#print axioms clear_transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
