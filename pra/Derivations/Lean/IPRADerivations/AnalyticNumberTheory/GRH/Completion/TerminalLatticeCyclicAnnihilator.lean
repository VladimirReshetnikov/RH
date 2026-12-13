import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicRecovery

/-! The trace solver's transition column agrees with the column
of a given power relation. Hence the same relation holds for
the polynomial actually read from the solver. -/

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
open GaussianRationalMatrixFiniteSums (negative_body_at sum_negative scalarBody scalar_body_at subst_scalarData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)
open TerminalLatticePolynomial (power subst_power exactTraces subst_exactTraces)
open TerminalTraceRecovery (subst_trace)
open RationalGaussianEmbedding (subst_embed)
open SpreadMatrixTrace (tr subst_tr)
open TerminalIndexedColumn (first equal)
open TerminalLatticePolynomial (annihilator polynomial accum accum_zero accum_succ subst_accum)
open TerminalLatticeKrylov (col col_at subst_col transition subst_transition down_at)
open SpreadCodedMatrixAlgebra (matAdd_congr matScale_congr same_refl)
open GaussianDeterminantSignTransport (negative_involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem recovered_column (A P s T m : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] relation A P s m) (t : Γ ⊢[PRAAx] initial A s T m) :
    Γ ⊢[PRAAx] same (col (transition (rows (modulus T m) m) m) m zero) (coefficients P m) m one := by
  unfold same row
  ipra_enter [hi,hj] with [hs,hn,h,t] using [subst_col,subst_transition,subst_rows,subst_modulus,
    subst_coefficients,subst_nonsingular,subst_initial,subst_relation]
  ipra_scope [i,j] sh Δ shifting [P,T,m]
  have e := recover _ _ _ _ _ _ hs hn h t hi
  have c := (transition_entry (modulus T' m') _ _ hi).eqTrans
    ((embed_negative _).eqTrans ((negative_congr e).eqTrans (negative_involution _ (embed_canonical _))))
  have d := (down_at (entries P' m') m' i zero hi (le_trans (Common.one_le_succ _) hi)).eqTrans
    (entry_at _ _ _ (slot_range _ _ hi))
  exact (col_at _ _ _ _ _ hi hj).eqTrans (c.eqTrans (d.eqSymm.eqTrans (col_at _ _ _ _ _ hi hj).eqSymm))

theorem evaluate_same (A B C s m : PTm n) (h : Γ ⊢[PRAAx] same B C m one) :
    Γ ⊢[PRAAx] same (polynomial A B s m) (polynomial A C s m) s s := by
  suffices ∀ j, (Γ ⊢[PRAAx] le j m) → (Γ ⊢[PRAAx] same (accum A B s m j) (accum A C s m j) s s) from
    this m (le_refl _)
  intro j hj
  ipra_binduct_upto j using [subst_same,subst_accum]
  · ipra_rw [accum_zero,accum_zero] using [subst_same]
    exact same_refl _ _ _
  · ipra_step [ih,hk] with [hj,h] using [subst_same,subst_accum]
    ipra_rw [accum_succ,accum_succ] using [subst_same]
    exact matAdd_congr ih (matScale_congr (read h (le_trans hk hj) (le_refl one)) (same_refl _ _ _))

theorem recovered_annihilator (A P s T m : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] relation A P s m) (t : Γ ⊢[PRAAx] initial A s T m) :
    Γ ⊢[PRAAx] annihilator (rows (modulus T m) m) A s m :=
  chain (evaluate_same _ _ _ _ _ (recovered_column _ _ _ _ _ hs hn h t)) h

#print axioms recovered_column
#print axioms evaluate_same
#print axioms recovered_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
