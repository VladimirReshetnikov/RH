import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSpike

/-! The sum over keys reproduces the original summand exactly,
including the zero prefix and every zero after the selected entry. -/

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

theorem key_row_start (p R D A i : PTm n) :
    Γ ⊢[PRAAx] keyRow p R D A i (succ (recordKey (entry A i))) ≐ powerTerm p R D (entry A i) :=
  (key_row_next _ _ _ _ _ _).eqTrans
    ((add_congr (key_row_before _ _ _ _ _) (key_hit _ _ _ _)).eqTrans
      ((add_commutative _ _).eqTrans (add_zero_right _ (RationalArithmetic.multiply_guard _ _))))

theorem key_row_tail (p R D A i t : PTm n) :
    Γ ⊢[PRAAx] keyRow p R D A i (succ (recordKey (entry A i)) + t) ≐ powerTerm p R D (entry A i) := by
  ipra_induct t using [subst_keyRow,subst_recordKey,subst_entry,subst_powerTerm]
  · ipra_rw [add_zero] using [subst_keyRow]
    exact key_row_start _ _ _ _ _
  · ipra_step [ih] using [subst_keyRow,subst_recordKey,subst_entry,subst_powerTerm]
    ipra_rw [add_succ] using [subst_keyRow]
    exact (key_row_next _ _ _ _ _ _).eqTrans
      ((add_congr ih (key_miss _ _ _ _ _ (Common.ne_of_lt (le_add_right _ _)))).eqTrans
        (add_zero_right _ (RationalArithmetic.multiply_guard _ _)))

theorem key_row_sum (p R D A i K : PTm n) (h : Γ ⊢[PRAAx] lt (recordKey (entry A i)) K) :
    Γ ⊢[PRAAx] keyRow p R D A i K ≐ powerTerm p R D (entry A i) := by
  ipra_rw [eq_add_of_le h] using [subst_keyRow]
  exact key_row_tail _ _ _ _ _ _

#print axioms key_row_start
#print axioms key_row_tail
#print axioms key_row_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
