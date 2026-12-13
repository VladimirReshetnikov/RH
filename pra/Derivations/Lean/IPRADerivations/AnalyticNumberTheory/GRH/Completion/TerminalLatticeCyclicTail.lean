import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicEquation

/-! Read a monic relation on the repeated generator. Multiplying
the Hankel matrix by its ascending coefficient column gives the
next m power traces, including the last one used in the solver. -/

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
open TerminalLatticePolynomial (exactTraces subst_exactTraces subst_power subst_polynomial)
open TerminalLatticeBlocks (repeatMatrix vector seed repeat_polynomial repeat_same repeat_power)
open TerminalLatticeJoint (inputs outputs second_power at_row read_mixed factor_hankel power_sum)
open TerminalTraceRecovery (hankel matrix subst_matrix trace subst_trace nonsingular subst_nonsingular)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadMatrixTrace (trace_eq tr subst_tr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relation (A P s m : PTm n) :=
  same (polynomial A (coefficients P m) s m) (power A s m) s s

ipra_subst relation

theorem acted (A P s m : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] relation A P s m) :
    Γ ⊢[PRAAx] same (rightMap (reversed (repeatMatrix A s) (seed s) (s*s) m)
        (coefficients P m) (s*s) m one)
      (vector (power A s m) s) (s*s) one := by
  have e := chain (flip (repeat_polynomial A (coefficients P m) s m hs))
    (chain (repeat_same hs h) (repeat_power _ _ _ hs))
  exact chain (flip (polynomial_on _ _ _ _ _)) (chain (post _ _ e) (second_power _ _ _ hs))

theorem applied (A P s m : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] relation A P s m) :
    Γ ⊢[PRAAx] same (col (rightMap (inputs A s m) (entries P m) (s*s) m m) (s*s) zero)
      (vector (power A s m) s) (s*s) one := by
  exact chain (slice_same (reverse_product _ _ _ _) hm)
    (chain (col_product _ _ _ _ _ _ hm) (acted _ _ _ _ hs h))

theorem tail_at (A P s T m i : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] relation A P s m) (t : Γ ⊢[PRAAx] exactTraces A s T m) :
    Γ ⊢[PRAAx] cell (rightMap (matrix T m) (entries P m) m m m) i zero ≐ tr (power A s (i+m)) s := by
  have hm := le_trans (Common.one_le_succ _) hi
  have a := chain (post (entries P m) m (factor_hankel _ _ _ _ hs t)) (assoc _ _ _ _ _ _ _)
  have b := chain (slice_same a hm) (col_product _ _ _ _ _ _ hm)
  have y := read_mixed A _ _ _ i _ hs (applied _ _ _ _ hs hm h)
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans ((read b hi (le_refl one)).eqTrans
    ((at_row _ _ _ _ _ _ hi).eqTrans (y.eqTrans (trace_eq (power_sum _ _ _ _)))))

#print axioms acted
#print axioms applied
#print axioms tail_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
