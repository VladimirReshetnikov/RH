import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSpike

/-! The column evaluation combines all matching rational scalars
before multiplying by the common power fraction. -/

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

def scalarKeyBody : PTm 2 :=
  keyScalar (entry (sndT (var 1)) (var 0)) (fstT (var 1))

def collectedScalar (A T k : PTm n) :=
  RationalFiniteSum.sum scalarKeyBody T (pairT k A)
ipra_subst collectedScalar

theorem scalar_key_at (A k i : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarKeyBody i (pairT k A) ≐ keyScalar (entry A i) k := by
  ipra_eval [scalarKeyBody,subst_keyScalar,subst_entry]

theorem key_column (p R D A T k : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.column keyMatrix k T (powerData p R D A) ≐
      multiply (collectedScalar A T k) (blendFactor p R D k) := by
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine Prf.eqTrans ?_ (RationalSumLinearity.sum_homogeneous scalarKeyBody T (blendFactor p R D k) (pairT k A))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_powerData,subst_blendFactor]
  rw [← column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((key_matrix_at _ _ _ _ _ _).eqTrans ?_)
  refine (multiply_commutative _ _).eqTrans (Prf.eqTrans ?_ (RationalSumLinearity.scaled_term _ _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) (scalar_key_at _ _ _).eqSymm

#print axioms scalar_key_at
#print axioms key_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
