import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicMonic

/-! The first m vectorized powers intertwine the original operator
with the companion of any degree m relation. The last column uses
the full matrix relation, with no assumption of minimal degree. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (companion unit next_column last_column subst_companion subst_unit)
open TerminalLatticeBlocks (slice_same)
open TerminalLatticeKrylov (col col_at col_product subst_col columns subst_columns column_at
  reversed subst_reversed orbit subst_orbit orbit_zero orbit_succ)
open TerminalCrossScalar (rows subst_rows)
open SpreadCodedMatrixAlgebra (matId subst_matId canonicalCells subst_canonicalCells
  rightMap_id_right rightMap_id_left same_refl)
open TerminalLatticeApprox (lift_canonical)
open TerminalLatticeJoint (lift_unit)
open TerminalLatticePolynomial (central subst_central power power_canonical power_central power_on
  polynomial polynomial_on polynomial_canonical polynomial_central annihilator)
open TerminalLatticeKrylov (transition down reverse_product)
open TerminalLatticeBlocks (ascending coefficient_column)
open TerminalLatticePolynomial (mapped subst_mapped subst_power)
open TerminalLatticeBlocks (repeatMatrix subst_repeatMatrix seed subst_seed full_orbit vector subst_vector)
open TerminalLatticeKrylov (col_orbit)
open TerminalLatticeJoint (inputs subst_inputs first_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input_cells (A s m : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] canonicalCells (inputs A s m) (s*s) m := by
  unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
  ipra_enter [hi,hj] with [hs] using [subst_inputs]
  ipra_scope [i,j] sh Δ shifting [A,s]
  have e := (column_at _ _ _ _ _ _ hi hj).eqTrans
    ((read (full_orbit A' s' j hs) hi (le_refl one)).eqTrans
      (TerminalLatticeBlocks.vector_at _ _ _ _ hi (le_refl one)))
  exact GaussianRationalHorner.canonical_congr e (SpreadCodedMatrixAlgebra.canonical_at
    (power_canonical _ _ _) (SpreadNeighborKronecker.inner i hs) (SpreadNeighborKronecker.outer hs hi))

theorem shift_column (A P s m j : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] relation A P s m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (col (rightMap (inputs A s m) (op P m) (s*s) m m) (s*s) j)
      (orbit (repeatMatrix A s) (seed s) (s*s) (succ j)) (s*s) one := by
  refine chain (col_product _ _ _ _ _ _ hj) ?_
  ipra_cases (lt_or_le (succ j) m) as [early,last] with [hs,h,hj]
  · have t := chain (compare_columns (next_column P m j hj early)) (slice_same (lift_unit _) early)
    refine chain (pre _ _ t) (chain (flip (col_product _ _ _ _ _ _ early)) ?_)
    exact chain (slice_same (rightMap_id_right _ _ _ (input_cells _ _ _ hs)) early) (col_orbit _ _ _ _ _ early)
  · have e := le_antisymm hj last
    ipra_rw [e] using [subst_same,subst_orbit]
    have hm := le_trans (Common.one_le_succ _) hj
    exact chain (pre _ _ (compare_columns (last_column P m j hj e)))
      (chain (flip (col_product _ _ _ _ _ _ hm)) (chain (applied A P s m hs hm h) (flip (full_orbit _ _ _ hs))))

theorem power_map (A P s m : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] relation A P s m) :
    Γ ⊢[PRAAx] mapped (inputs A s m) (op P m) (repeatMatrix A s) (s*s) m := by
  unfold mapped same row
  ipra_enter [hi,hj] with [hs,h] using [subst_relation,subst_op,subst_rightMap,subst_inputs,subst_repeatMatrix]
  ipra_scope [i,j] sh Δ shifting [A,P,s,m]
  have t := shift_column A' P' s' m' j hs h hj
  ipra_rw [orbit_succ] at t using [subst_same]
  have u := chain (col_product (repeatMatrix A' s') (inputs A' s' m') (s'*s') _ _ _ hj)
    (pre _ _ (col_orbit _ _ _ _ _ hj))
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    ((read (chain t (flip u)) hi (le_refl one)).eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

#print axioms input_cells
#print axioms shift_column
#print axioms power_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
