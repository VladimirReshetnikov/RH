import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAlign

/-! Each aligned column of the sample matrix reduces to one
weighted power fraction by rational homogeneity. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteFubini (rowFirst row_sum_at columnFirst column_sum_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem aligned_column (f : PTm 3) (p R D r t j b : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      agreesWith (Syn.shift p) (Syn.shift R) (Syn.shift D)
        (inst3 f (var 0) (Syn.shift j) (Syn.shift t)) (Syn.shift b))) :
    Γ ⊢[PRAAx] RationalFiniteFubini.column (termMatrix f) j r (powerData p R D t) ≐
      multiply (columnScalar f r t j) (blendFactor p R D b) := by
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine Prf.eqTrans ?_ (RationalSumLinearity.sum_homogeneous (GaussianRationalFubini.columnBody (scalarMatrix f))
    r (blendFactor p R D b) (pairT j t))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_blendFactor,subst_powerData]
  rw [← column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((term_matrix_at _ _ _ _ _ _ _).eqTrans ?_)
  refine (h.allOpen.wk.impE hi).eqTrans ((multiply_commutative _ _).eqTrans
    (Prf.eqTrans ?_ (RationalSumLinearity.scaled_term _ _ _ _).eqSymm))
  refine multiply_congr (.eqRefl _) ?_
  rw [← scalar_matrix_at]
  exact (column_entry _ _ _ _).eqSymm

#print axioms aligned_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
