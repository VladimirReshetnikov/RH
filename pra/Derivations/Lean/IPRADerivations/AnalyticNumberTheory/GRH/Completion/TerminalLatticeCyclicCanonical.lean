import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization

/-! Compute the exact output of the trace solver. Each entry of
the recovered polynomial is the canonical rational code for the
corresponding supplied coefficient, even for a raw input list. -/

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
open TerminalLatticeBlocks (ascending subst_ascending)
open GaussianDeterminantSignTransport (negative_involution)
open TerminalTraceGenerator (powers)
open RationalNormalForm (wellFormed)
open RationalArithmetic (recode subst_recode recode_guard guard_congr)
open RationalGaussianEmbedding (embed_recode)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev canonicalBody := RationalPolynomialBuffersGaussianEmbedding.canonicalBody
abbrev normalized (F m : PTm n) := RationalPolynomialBuffersGaussianEmbedding.normalized F m
ipra_subst normalized [RationalPolynomialBuffersGaussianEmbedding.subst_normalized]

theorem normalized_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (normalized F m) i ≐ recode (entry F i) :=
  RationalPolynomialBuffersGaussianEmbedding.normalized_at F m i hi

theorem modulus_guard (T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (entry (modulus T m) i) := by
  have e := (entry_congr (row_at (modulus T m) m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)
  exact guard_congr e.eqSymm (TerminalLatticeSolver.original _ _ _ _ hi)

theorem coefficient_at (T F m i : PTm n) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] initial (op (ascending F m) m) m T m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (modulus T m) i ≐ recode (entry F i) := by
  have hm := le_trans (Common.one_le_succ _) hi
  have e := recover _ _ _ _ _ _ hm hn (companion_power _ _ hm) h hi
  have a := (opposite F m _ (slot_range _ _ hi)).eqTrans
    (negative_congr (embed_congr (entry_congr (.eqRefl _) (slot_complement _ _ hi))))
  exact canonical_equal_of_embedding _ _ (modulus_guard _ _ _ hi) (recode_guard _)
    (e.eqTrans ((negative_congr a).eqTrans ((negative_involution _ (embed_canonical _)).eqTrans
      (embed_recode _).eqSymm)))

theorem literal_modulus (T F m : PTm n) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] initial (op (ascending F m) m) m T m) :
    Γ ⊢[PRAAx] modulus T m ≐ normalized F m := by
  apply sequence_congr_bounded
  ipra_enter [hi] with [hn,h] using [subst_nonsingular,subst_initial,subst_op,subst_ascending,
    TerminalLocalSolver.subst_solve,TerminalTraceRecovery.subst_hankel,TerminalTraceRecovery.subst_tail]
  have a := coefficient_at _ _ _ _ hn h hi
  exact (sequence_decode TerminalInverseColumn.body hi).eqSymm.eqTrans (a.eqTrans
    ((normalized_at _ _ _ hi).eqSymm.eqTrans (sequence_decode canonicalBody hi)))

#print axioms normalized_at
#print axioms modulus_guard
#print axioms coefficient_at
#print axioms literal_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
