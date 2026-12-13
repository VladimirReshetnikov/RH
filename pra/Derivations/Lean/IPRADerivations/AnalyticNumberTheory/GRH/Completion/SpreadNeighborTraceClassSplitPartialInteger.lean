import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTables

/-! The column permutation and mixing preserve integer cells,
including in the two degenerate cases k = 0 and k = u. -/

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

theorem front_integer (hk : Γ ⊢[PRAAx] le k u)
    (ha : Γ ⊢[PRAAx] integerCells A (two*u)) (hb : Γ ⊢[PRAAx] integerCells B (two*u)) :
    Γ ⊢[PRAAx] integerCells (front A B u k) (two*u) := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hk,ha,hb] using [subst_front,subst_cell,subst_isIntCell,subst_integerCells]
  ipra_scope [v,w] sh Δ shifting [A,B,k,u]
  have a := front_col A' B' k' hj
  unfold matchesCol at a
  ipra_specialize a at v as e with [hi] using [subst_cell]
  refine isIntCell_congr e.eqSymm (integerCells_at ?_ hi (index_lt hk hj))
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hj).andE₁) as [l,r] with [ha,hb]
  · ipra_rw [select_zero _ _ _ l] using [subst_integerCells]
    exact ha
  · ipra_rw [select_one _ _ _ r] using [subst_integerCells]
    exact hb

theorem integer_resize {v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) (h : Γ ⊢[PRAAx] integerCells A u) :
    Γ ⊢[PRAAx] integerCells A v := by
  ipra_rw [e.eqSymm] using [subst_integerCells]
  exact h

#print axioms front_integer
#print axioms integer_resize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
