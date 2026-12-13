import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRecord

/-! Group equal power records using the record with its scalar
erased as an internal index. This bound includes every key, even
when the list has nonstandard length. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

def recordKey (v : PTm n) := reweight v scalarZero
ipra_subst recordKey

def keyBody : PTm 2 := recordKey (entry (var 1) (var 0))

def keyCount (A T : PTm n) := succ (ap2 (sumF keyBody) T A)
ipra_subst keyCount

theorem key_at (A T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] lt (recordKey (entry A i)) (keyCount A T) := by
  have h := Common.lt_succ_of_le (sum_term_le keyBody (x := A) hi)
  simp only [keyBody,inst2,subst_recordKey,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact h

#print axioms key_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
