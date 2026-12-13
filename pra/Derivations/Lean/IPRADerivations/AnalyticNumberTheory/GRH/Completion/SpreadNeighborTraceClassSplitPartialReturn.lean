import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTower

/-! Assembling inverse rows in the common order preserves p-integrality
and canonical form, even when the residual inverse has denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open SpreadNeighborOrdinaryBlock (lt_two_cases)

theorem rear_cells (hk : Γ ⊢[PRAAx] le k u)
    (ha : Γ ⊢[PRAAx] canonicalCells A (two*u) (two*u))
    (hb : Γ ⊢[PRAAx] canonicalCells B (two*u) (two*u)) :
    Γ ⊢[PRAAx] canonicalCells (rear A B u k) (two*u) (two*u) := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] with [hk,ha,hb] using [subst_rear,subst_cell,subst_canonicalCells]
  ipra_scope [v,w] sh Δ shifting [A,B,k,u]
  have a := rear_row A' B' k' hi
  unfold matchesRow at a
  ipra_specialize a at w as e with [hj] using [subst_cell]
  refine GaussianRationalHorner.canonical_congr e (canonical_at ?_ (index_lt hk hi) hj)
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [l,r] with [ha,hb]
  · ipra_rw [select_zero _ _ _ l] using [subst_canonicalCells]
    exact ha
  · ipra_rw [select_one _ _ _ r] using [subst_canonicalCells]
    exact hb

theorem rear_local (hk : Γ ⊢[PRAAx] le k u)
    (ha : Γ ⊢[PRAAx] matIntegral p A (two*u) (two*u))
    (hb : Γ ⊢[PRAAx] matIntegral p B (two*u) (two*u)) :
    Γ ⊢[PRAAx] matIntegral p (rear A B u k) (two*u) (two*u) := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hk,ha,hb] using [subst_rear,subst_cell,subst_matIntegral]
  ipra_scope [v,w] sh Δ shifting [A,B,k,u]
  have a := rear_row A' B' k' hi
  unfold matchesRow at a
  ipra_specialize a at w as e with [hj] using [subst_cell]
  refine qDivisible_congr _ _ e.eqSymm (matDivisible_at ?_ (index_lt hk hi) hj)
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [l,r] with [ha,hb]
  · ipra_rw [select_zero _ _ _ l] using [subst_matDivisible]
    exact ha
  · ipra_rw [select_one _ _ _ r] using [subst_matDivisible]
    exact hb

#print axioms rear_cells
#print axioms rear_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
