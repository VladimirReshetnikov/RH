import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicTail

/-! Convert the ascending right-hand side of a companion equation
to the descending signed coefficients read by the trace solver.
All equalities compare the actual embedded rational entries. -/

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
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending transition_entry)
open TerminalTraceRecovery (trace matrix subst_matrix vector subst_vector at_vector moments
  subst_moments modulus subst_modulus at_modulus nonsingular subst_nonsingular)
open RationalGaussianEmbedding (embed embed_negative embed_congr embed_one embed_multiply embed_canonical)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qnegative)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalMatrixFiniteSums (sum_negative scalarBody scalar_body_at subst_scalarData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem entry_at (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (entries P m) i zero ≐ embed (entry P i) := by
  have a := (entry_congr (row_at P m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans (embed_congr a)

theorem opposite (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (entry (ascending P m) i) ≐ qnegative (embed (entry P (slot m i))) := by
  refine (embed_congr (ascending_at _ _ _ hi)).eqTrans ((embed_multiply _ _).eqTrans ?_)
  exact (qmul_congr embed_one (.eqRefl _)).eqTrans
    ((one_mul_canonical _ (embed_canonical _)).eqTrans (embed_negative _))

theorem reversed_entry (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (lift (vector (ascending P m) m) m) i zero ≐ qnegative (cell (entries P m) i zero) := by
  have v := (opposite P m _ (slot_range _ _ hi)).eqTrans
    (negative_congr ((embed_congr (entry_congr (.eqRefl P) (slot_complement m i hi))).eqTrans
      (entry_at _ _ _ hi).eqSymm))
  exact (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans
    ((embed_congr (at_vector _ _ _ hi)).eqTrans v)

theorem negate_right (x y : PTm n) :
    Γ ⊢[PRAAx] qmul x (qnegative y) ≐ qnegative (qmul x y) :=
  (qmul_commutative _ _).eqTrans ((negative_product _ _).eqSymm.eqTrans (negative_congr (qmul_commutative _ _)))

theorem signed_moment (T P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments T (ascending P m) m) i zero ≐
      qnegative (cell (rightMap (matrix T m) (entries P m) m m m) i zero) := by
  have hm := le_trans (Common.one_le_succ _) hi
  refine (right_map_cell _ _ _ _ _ _ _ hi hm).eqTrans
    (Prf.eqTrans ?_ (negative_congr (right_map_cell _ _ _ _ _ _ _ hi hm).eqSymm))
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  refine Prf.eqTrans ?_ (sum_negative scalarBody _ _)
  ipra_qsum_congr [hk] using [subst_scalarData,subst_matrix,subst_entries,subst_lift,subst_vector,subst_ascending]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (reversed_entry _ _ _ hk)).eqTrans
    ((negate_right _ _).eqTrans (negative_congr (scalar_body_at _ _ _ _ _).eqSymm)))

#print axioms entry_at
#print axioms opposite
#print axioms reversed_entry
#print axioms negate_right
#print axioms signed_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
