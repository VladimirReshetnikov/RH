import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointColumns

/-! Rotate the rightmost generator power through the trace.
This combines the two generator exponents without any commutation
hypothesis on the middle matrix. -/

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
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical mapped)
open SpreadCodedMatrixAlgebra (rightMap_canonical rightMap_id_left)
open SpreadMatrixTrace (tr cyclic trace_eq)
open TerminalLatticeKrylov (sample col col_at col_orbit col_product)
open TerminalLatticeBlocks (vector seed repeatMatrix repeat_power vector_product full_orbit slice_same
  diagonalRow trace_vector)
open TerminalIndexedMatrix (lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_sum (A s k i : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (power A s k) (power A s i) s s s) (power A s (k+i)) s s := by
  ipra_binduct_upto k using [subst_same,subst_rightMap,subst_power]
  · ipra_rw [power_zero,zero_add] using [subst_same,subst_rightMap,subst_power]
    exact rightMap_id_left _ _ _ (power_canonical _ _ _)
  · ipra_step [ih,_hi] using [subst_same,subst_rightMap,subst_power]
    ipra_rw [succ_add,power_succ,power_succ] using [subst_same,subst_rightMap,subst_power]
    exact chain (assoc _ _ _ _ _ _ _) (pre _ _ ih)

theorem rotate (A W s i k j : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap (power A s i)
      (rightMap (power W s j) (power A s k) s s s) s s s) s ≐ mixed A W s (k+i) j := by
  refine (trace_eq (flip (assoc _ _ _ _ _ _ _))).eqTrans ((cyclic _ _ _ _).eqTrans ?_)
  exact trace_eq (chain (flip (assoc _ _ _ _ _ _ _)) (post _ _ (power_sum _ _ _ _)))

theorem at_column (A W X s m k j : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hk : Γ ⊢[PRAAx] lt k m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m) :
    Γ ⊢[PRAAx] same (col (rightMap (inputs A s m) (lift (TerminalLatticeMixed.orbit X m j) m)
      (s*s) m m) (s*s) k) (vector (rightMap (power W s j) (power A s k) s s s) s) (s*s) one := by
  have a := chain (col_orbit _ _ _ _ _ hk) (full_orbit A s k hs)
  refine chain (slice_same (walk_map _ _ _ _ _ j h) hk) (chain (col_product _ _ _ _ _ _ hk) ?_)
  exact chain (pre _ _ a) (chain (post _ _ (flip (repeat_power _ _ _ hs))) (vector_product _ _ _ hs))

theorem shifted_trace (A W b s i k j : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hb : Γ ⊢[PRAAx] same b (vector (rightMap (power W s j) (power A s k) s s s) s) (s*s) one) :
    Γ ⊢[PRAAx] sample (repeatMatrix A s) (diagonalRow s) b (s*s) i ≐ mixed A W s (k+i) j := by
  have v := first_power A _ _ _ i hs hb (rightMap_canonical _ _ _ _ _)
  exact (read (pre _ _ v) (le_refl one) (le_refl one)).eqTrans
    ((trace_vector _ _ (rightMap_canonical _ _ _ _ _)).eqTrans (rotate _ _ _ _ _ _))

#print axioms power_sum
#print axioms rotate
#print axioms at_column
#print axioms shifted_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
