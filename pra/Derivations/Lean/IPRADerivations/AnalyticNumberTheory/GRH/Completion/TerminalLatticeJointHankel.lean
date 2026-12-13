import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointWalk

/-! The unweighted Hankel matrix is exactly a product of two
rectangular orbit matrices. The trace of the highest power read
here has index twice the degree minus two. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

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
open TerminalLatticePolynomial (exactTraces subst_exactTraces power subst_power)
open TerminalTraceRecovery (hankel subst_hankel trace subst_trace at_matrix)
open TerminalLatticeKrylov (columns subst_columns rows subst_rows product_entry)
open TerminalLatticeBlocks (repeatMatrix subst_repeatMatrix diagonalRow subst_diagonalRow
  seed subst_seed power_sample)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadMatrixTrace (tr subst_tr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (A s m : PTm n) := columns (repeatMatrix A s) (seed s) (s*s) m
def outputs (A s m : PTm n) := rows (repeatMatrix A s) (diagonalRow s) (s*s) m
ipra_subst inputs
ipra_subst outputs

theorem factor_hankel (A s T m : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] exactTraces A s T m) :
    Γ ⊢[PRAAx] same (lift (hankel T m) m)
      (rightMap (outputs A s m) (inputs A s m) m (s*s) m) m m := by
  unfold same row
  ipra_enter [hi,hj] with [h,hs] using [subst_exactTraces,subst_hankel,subst_lift,subst_rightMap,
    subst_outputs,subst_inputs]
  ipra_scope [i,j] sh Δ shifting [A,s,m]
  have u : Δ ⊢[PRAAx] lt (succ (i+j)) (m'+m') :=
    le_congr ((succ_add i (succ j)).eqTrans (congrSucc (add_succ i j))) (.eqRefl _) (Common.add_le_add hi hj)
  ipra_specialize h at (i+j) as t with [u] using [exactTraces,subst_embed,subst_trace,subst_tr,subst_power]
  exact (at_matrix _ _ _ _ hi hj).eqTrans (t.eqTrans ((power_sample A' s' (i+j) hs).eqSymm.eqTrans
    (product_entry _ _ _ _ _ _ _ hi hj).eqSymm))

#print axioms factor_hankel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
