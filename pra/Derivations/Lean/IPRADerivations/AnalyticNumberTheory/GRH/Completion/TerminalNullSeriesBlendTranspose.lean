import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendCollect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendDiagonal

/-! Fubini realizes collection as an equality of rational power
sums. Every absent key has zero collected scalar. -/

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

theorem collected_sum (p R D A T : PTm n) :
    Γ ⊢[PRAAx] powerSum p R D A T ≐ powerSum p R D (collectedTable A T) (keyCount A T) := by
  refine Prf.eqTrans ?_ ((RationalFiniteFubini.fubini keyMatrix T (keyCount A T) (powerData p R D A)).eqTrans ?_)
  · refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_powerData,subst_keyCount]
    exact (power_body_at _ _ _ _ _).eqTrans
      ((row_sum_at _ _ _ _).eqTrans (key_row_sum _ _ _ _ _ _ (key_at _ _ _ hi))).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_pairT,subst_powerData,subst_keyCount,subst_collectedTable]
  exact (column_sum_at _ _ _ _).eqTrans
    ((power_body_at _ _ _ _ _).eqTrans (collected_term _ _ _ _ _ _ hk)).eqSymm

theorem unused_key (A T k : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (recordKey (entry (Syn.shift A) (var 0)) ≐ Syn.shift k))) :
    Γ ⊢[PRAAx] collectedScalar A T k ≐ scalarZero := by
  apply TerminalJetChain.sum_of_zero
  ipra_enter [hi] using [subst_pairT,subst_scalarZero]
  exact (scalar_key_at _ _ _).eqTrans (select_zero _ _ _ (eqb_of_ne (h.allOpen.wk.impE hi)))

#print axioms collected_sum
#print axioms unused_key

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
