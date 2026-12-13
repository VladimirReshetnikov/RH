import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovTables

/-! The recovery test only needs the individual moments a U^t b
for 0 ≤ t ≤ 2m−2. The row and column tables can be rectangular. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open RationalGaussianEmbedding (embed subst_embed)
open TerminalTraceRecovery (trace subst_trace hankel subst_hankel)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open TerminalIndexedMatrix (lift subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_entry (U a b r m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rightMap (rows U a r m) (columns U b r m) m r m) i j ≐ sample U a b r (i+j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (pairing _ _ _ _ _ _))
  unfold paired
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ (le_refl one) (le_refl one)).eqSymm
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hk] with [hi,hj] using [subst_rows,subst_columns,subst_dual,subst_orbit,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (row_at _ _ _ _ _ _ hi hk)
    (column_at _ _ _ _ _ _ hk hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

def matchesTrace (p k U a b r T m : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m + Syn.shift m) ⟶
    qDivisible (Syn.shift p) (Syn.shift k)
      (qsub (embed (trace (Syn.shift T) (var 0)))
        (sample (Syn.shift U) (Syn.shift a) (Syn.shift b) (Syn.shift r) (var 0))))

ipra_subst matchesTrace [Syn.subst_shift,Syn.shift_subst,subst_trace,subst_embed,subst_sample,
  subst_qsub,subst_qDivisible]

theorem recovery (p k U a b r T m : PTm n) (h : Γ ⊢[PRAAx] matchesTrace p k U a b r T m) :
    Γ ⊢[PRAAx] matDivisible p k (matSub (lift (hankel T m) m)
      (rightMap (rows U a r m) (columns U b r m) m r m) m m) m m := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [h] using [subst_matchesTrace,subst_hankel,subst_lift,
    subst_matSub,subst_rightMap,subst_rows,subst_columns]
  ipra_scope [i,j] sh Δ shifting [m,T]
  have bound : Δ ⊢[PRAAx] lt (succ (i+j)) (m'+m') :=
    le_congr ((succ_add i (succ j)).eqTrans (congrSucc (add_succ i j))) (.eqRefl _) (Common.add_le_add hi hj)
  ipra_specialize h at (i+j) as t with [bound] using [matchesTrace,subst_qDivisible,
    subst_qsub,subst_embed,subst_trace,subst_sample]
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (qsub_congr (TerminalTraceRecovery.at_matrix T' m' i j hi hj) (product_entry _ _ _ _ _ _ _ hi hj))).eqSymm t

#print axioms product_entry
#print axioms recovery

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
