import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksMonic

/-! Identify a column of the rational matrix walk with the
corresponding Gaussian orbit and the whole fiber with its Krylov
matrix. The starting matrix can be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeKrylov (col col_at col_product subst_col columns subst_columns column_at
  reversed subst_reversed orbit subst_orbit orbit_zero orbit_succ)
open TerminalIndexedLattice (walk subst_walk start)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeSpan (fiber subst_fiber fiber_column)
open SpreadCodedMatrixAlgebra (same_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slice_same {A B r s j : PTm n} (h : Γ ⊢[PRAAx] same A B r s)
    (hj : Γ ⊢[PRAAx] lt j s) : Γ ⊢[PRAAx] same (col A r j) (col B r j) r one := by
  unfold same row
  ipra_enter [hi,ht] with [h,hj] using [subst_same,subst_col]
  exact (col_at _ _ _ _ _ hi ht).eqTrans ((read h hi hj).eqTrans (col_at _ _ _ _ _ hi ht).eqSymm)

theorem walk_orbit (A B s k j : PTm n) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] same (col (lift (walk A B s j) s) s k)
      (orbit (lift A s) (col (lift B s) s k) s j) s one := by
  ipra_binduct_upto j using [subst_same,subst_col,subst_lift,subst_walk,subst_orbit]
  · ipra_rw [start,orbit_zero] using [subst_same,subst_col,subst_lift]
    exact same_refl _ _ _
  · ipra_step [ih,_hj] with [hk] using [subst_same,subst_col,subst_lift,subst_walk,subst_orbit]
    ipra_scope j sh Δ shifting [A,B,s]
    ipra_rw [orbit_succ] using [subst_same]
    have a := TerminalLatticeSpan.next (Γ := Δ) A' B' s' j
    exact chain (slice_same (flip a) hk) (chain (col_product _ _ _ _ _ _ hk) (pre _ _ ih))

theorem fiber_orbit (A B s k : PTm n) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] same (lift (fiber A B s k) s)
      (columns (lift A s) (col (lift B s) s k) s s) s s := by
  unfold same row
  ipra_enter [hi,hj] with [hk] using [subst_lift,subst_fiber,subst_columns,subst_col]
  ipra_scope [i,j] sh Δ shifting [A,B,s,k]
  have a := TerminalIndexedColumn.get (fiber_column A' B' _ _ _ hk hj) hi
  have e := read (walk_orbit A' B' s' k' j hk) hi (le_refl one)
  exact a.eqTrans ((col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    (e.eqTrans (column_at _ _ _ _ _ _ hi hj).eqSymm))

#print axioms slice_same
#print axioms walk_orbit
#print axioms fiber_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
