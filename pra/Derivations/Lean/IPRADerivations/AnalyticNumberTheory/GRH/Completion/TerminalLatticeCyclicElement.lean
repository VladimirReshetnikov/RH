import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicShort

/-! Read any degree < m coefficient list in the same vectorized
power basis. The coefficient column for the trace solver is in
ascending order, while polynomial evaluation reads descending rows. -/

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
open TerminalLatticeBlocks (repeatMatrix subst_repeatMatrix seed subst_seed full_orbit vector)
open TerminalLatticeKrylov (col_orbit)
open TerminalLatticeJoint (inputs subst_inputs first_column)
open TerminalLatticeKrylov (only_zero down_at subst_down)
open TerminalLatticePolynomial (value subst_value on_vector)
open TerminalLatticeBlocks (repeat_value vector_product)
open TerminalLatticeJoint (vector_congr)
open TerminalTraceRecovery (subst_vector at_vector)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalGaussianEmbedding (embed_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMultiplicationMatrix (slot_range slot_complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_input (H m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (col (down (lift (TerminalTraceRecovery.vector H m) m) m) m zero)
      (matrix (rows H m) m one) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hm] using [subst_col,subst_down,subst_lift,subst_vector,subst_matrix,subst_rows]
  ipra_scope [i,t] sh Δ shifting [H,m]
  ipra_rw [only_zero _ ht] using [subst_cell]
  have u := slot_range _ _ hi
  have e := (at_vector H' m' _ u).eqTrans (entry_congr (.eqRefl _) (slot_complement _ _ hi))
  refine (col_at _ _ _ _ _ hi (le_refl one)).eqTrans ((down_at _ _ _ _ hi hm).eqTrans ?_)
  exact (matrix_lookup _ _ _ _ _ u hm).eqTrans ((embed_congr e).eqTrans
    ((entry_at H' m' _ hi).eqSymm.eqTrans ((matrix_lookup _ _ _ _ _ hi hm).eqTrans
      (matrix_lookup _ _ _ _ _ hi (le_refl one)).eqSymm)))

theorem element_vector (A H s m : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (col (rightMap (inputs A s m) (lift (TerminalTraceRecovery.vector H m) m)
        (s*s) m m) (s*s) zero)
      (vector (value A (rows H m) s m) s) (s*s) one := by
  have t := chain (slice_same (reverse_product (inputs A s m)
    (lift (TerminalTraceRecovery.vector H m) m) (s*s) m) hm)
    (chain (col_product _ _ _ _ _ _ hm) (pre _ _ (coefficient_input H m hm)))
  refine chain t (chain (flip (on_vector _ _ _ _ _)) ?_)
  exact chain (post _ _ (flip (repeat_value _ _ _ _ hs))) (chain (vector_product _ _ _ hs)
    (vector_congr hs (rightMap_id_right _ _ _ (polynomial_canonical _ _ _ _))))

#print axioms coefficient_input
#print axioms element_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
