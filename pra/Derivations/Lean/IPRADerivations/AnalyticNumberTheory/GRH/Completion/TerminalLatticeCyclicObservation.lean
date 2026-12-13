import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicElement

/-! The trace solver for an element H uses exactly the traces
of A^i H(A). An observation table has just one denominator D
for all m readings. -/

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
open TerminalLatticeKrylov (col col_product col_at)
open TerminalLatticeBlocks (slice_same trace_vector diagonalRow)
open TerminalLatticeJoint (factor_hankel first_power at_row)
open TerminalLatticePolynomial (exactTraces subst_exactTraces value subst_value power subst_power polynomial_canonical)
open TerminalTraceRecovery (at_polynomial polynomial subst_polynomial nonsingular subst_nonsingular signed)
open TerminalCrossScalar (rows subst_rows)
open SpreadMatrixTrace (tr subst_tr)
open RationalIntegerNormalization (normalize)
open RationalGaussianEmbedding (embed)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedColumn (first equal)
open SpreadCodedMatrixAlgebra (rightMap_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reading (A H s m i : PTm n) :=
  tr (rightMap (power A s i) (value A (rows H m) s m) s s s) s
ipra_subst reading

def observes (A H s m V D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    embed (normalize (signed (Syn.shift V) (var 0)) (Syn.shift D)) ≐
      reading (Syn.shift A) (Syn.shift H) (Syn.shift s) (Syn.shift m) (var 0))
ipra_subst observes [Syn.subst_shift,Syn.shift_subst,signed,ZT.subst]

theorem element_moment (A H s T m i : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] exactTraces A s T m) :
    Γ ⊢[PRAAx] cell (TerminalTraceRecovery.moments T H m) i zero ≐ reading A H s m i := by
  have hm := le_trans (Common.one_le_succ _) hi
  let B := lift (TerminalTraceRecovery.vector H m) m
  have a := chain (post B m (factor_hankel _ _ _ _ hs h)) (assoc _ _ _ _ _ _ _)
  have b := chain (slice_same a hm) (col_product _ _ _ _ _ _ hm)
  have y := first_power A _ _ s i hs (element_vector A H s m hs hm) (polynomial_canonical _ _ _ _)
  refine (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans ((read b hi (le_refl one)).eqTrans ?_)
  exact (at_row _ _ _ _ _ _ hi).eqTrans ((read (pre (diagonalRow s) one y)
    (le_refl one) (le_refl one)).eqTrans (trace_vector _ _ (rightMap_canonical _ _ _ _ _)))

theorem observation_solution (A H s T m V D : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] exactTraces A s T m) (v : Γ ⊢[PRAAx] observes A H s m V D) :
    Γ ⊢[PRAAx] first (TerminalTraceRecovery.moments T (polynomial T V D m) m)
      (TerminalTraceRecovery.moments T H m) m := by
  unfold first equal
  ipra_enter [hi] with [hs,hn,h,v] using [subst_nonsingular,subst_exactTraces,subst_observes,
    TerminalTraceRecovery.subst_moments,subst_polynomial]
  ipra_scope i sh Δ
  ipra_specialize v at i as e with [hi] using [observes,subst_reading,signed,ZT.subst]
  exact (at_polynomial _ _ _ _ _ hn hi).eqTrans (e.eqTrans (element_moment _ _ _ _ _ _ hs hi h).eqSymm)

#print axioms element_moment
#print axioms observation_solution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
