import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksCoefficients

/-! Read the shared generator annihilator on any matrix of starting
columns. The integral defining coefficients then give the first
monic equation without a separate relation witness. -/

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
open TerminalLatticeKrylov (transition reverse_product)
open TerminalLatticePolynomial (annihilator subst_annihilator vector_root)
open TerminalCrossScalar (rows subst_rows)
open RationalGaussianEmbedding (scalarOne)
open TerminalIndexedMatrix (mul subst_mul)
open TerminalIndexedCompanion (unit)
open TerminalLatticeSpan (relation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fiber_sum (A B F s k : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hk : Γ ⊢[PRAAx] lt k s) :
    let b := col (lift B s) s k
    Γ ⊢[PRAAx] same (col (mul (lift (fiber A B s k) s) (lift (rows (ascending F s) s) s) s) s zero)
      (rightMap (reversed (lift A s) b s s) (col (transition (rows F s) s) s zero) s s one) s one := by
  intro b
  let L := lift (rows (ascending F s) s) s
  have h := post L s (fiber_orbit A B s k hk)
  exact chain (slice_same (chain h (reverse_product _ _ _ _)) hs)
    (chain (col_product _ _ _ _ _ _ hs) (pre _ _ (coefficient_column _ _ hs)))

theorem relation_of_annihilator (A B F s : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] annihilator (rows F s) (lift A s) s s) :
    Γ ⊢[PRAAx] relation A B s (ascending F s) := by
  unfold relation TerminalIndexedColumn.equal
  ipra_enter [hk,hi] with [hs,h] using [subst_annihilator,subst_lift,subst_walk,subst_fiber,subst_rows,
    subst_mul,subst_ascending]
  ipra_scope [k,i] sh Δ shifting [A,B,F,s]
  have a := walk_orbit A' B' s' k s' hk
  have t := chain (fiber_sum A' B' F' s' k hs hk) (vector_root _ _ _ _ _ hs h)
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    ((read (chain a (flip t)) hi (le_refl one)).eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

theorem generator_monic (p A F s : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] annihilator (rows F s) (lift A s) s s)
    (f : Γ ⊢[PRAAx] TerminalWeightedLocal.coefficients p scalarOne F s) :
    Γ ⊢[PRAAx] satisfiesMonic p A s :=
  equation (.andI (integral_ascending _ _ _ hp f)
    (relation_of_annihilator A (unit s) F s hs h))

#print axioms fiber_sum
#print axioms relation_of_annihilator
#print axioms generator_monic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
