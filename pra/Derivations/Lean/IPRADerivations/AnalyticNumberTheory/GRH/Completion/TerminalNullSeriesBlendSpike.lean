import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMatch

/-! Spread each original summand over the key range as a single
nonzero entry of an internal matrix. -/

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

def keyMatrix : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  keyTerm (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 0)) (var 1)

theorem key_matrix_at (p R D A i k : PTm n) :
    Γ ⊢[PRAAx] inst3 keyMatrix i k (powerData p R D A) ≐ keyTerm p R D (entry A i) k := by
  ipra_eval [keyMatrix,powerData,subst_keyTerm,subst_entry]

def keyRow (p R D A i K : PTm n) :=
  RationalFiniteFubini.row keyMatrix i K (powerData p R D A)
ipra_subst keyRow

theorem key_row_next (p R D A i K : PTm n) :
    Γ ⊢[PRAAx] keyRow p R D A i (succ K) ≐
      RationalArithmetic.add (keyRow p R D A i K) (keyTerm p R D (entry A i) K) := by
  refine (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) ?_)
  unfold RationalFiniteSum.term
  exact (row_entry _ _ _ _).eqTrans (key_matrix_at _ _ _ _ _ _)

theorem key_row_before (p R D A i : PTm n) :
    Γ ⊢[PRAAx] keyRow p R D A i (recordKey (entry A i)) ≐ scalarZero := by
  apply TerminalJetChain.sum_of_zero
  ipra_enter [h] using [subst_powerData,subst_pairT,subst_scalarZero,subst_recordKey,subst_entry]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((key_matrix_at _ _ _ _ _ _).eqTrans (key_miss _ _ _ _ _ ?_))
  exact .impI ((Common.ne_of_lt h).wk.impE Prf.hyp0.eqSymm)

#print axioms key_matrix_at
#print axioms key_row_next
#print axioms key_row_before

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
