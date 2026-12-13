import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesStep

/-! Use one uniform choice index for each coupling and internal path.
The flattened sum supplies the coefficient identity of the walk. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalFiniteFubini (subst_column)
open GaussianRationalFubini (row_body_at row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def xiChoices (p N J m : PTm n) := m*pathWidth N (repeatedCount p J m)
ipra_subst xiChoices

def xiRowsData (p N A J B m : PTm n) := pairT (xiData p N A J B) (repeatedCount p J m)
ipra_subst xiRowsData

def xiRows : PTm 3 :=
  inst2 xiFlatBody (var 1) (pairT (fstT (var 2)) (pairT (sndT (var 2)) (var 0)))

theorem xi_rows_at (p N A J B m j t : PTm n) :
    Γ ⊢[PRAAx] inst3 xiRows j t (xiRowsData p N A J B m) ≐
      inst2 xiFlatBody t (xiFlatData p N A J B (repeatedCount p J m) j) := by
  unfold xiRows
  rw [inst3]
  simp only [subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  unfold xiRowsData xiFlatData
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_pairT]

theorem xi_rows_sum (p N A J B m : PTm n) :
    Γ ⊢[PRAAx] rowCoefficients xiRows (xiChoices p N J m) (xiRowsData p N A J B m)
      (xiTable p N A J B m) N := by
  unfold rowCoefficients
  ipra_enter [hj] using [subst_xiChoices,subst_xiRowsData,subst_xiTable]
  refine (xi_flat_at _ _ _ _ _ _ _ hj).eqTrans ?_
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_xiRowsData,subst_xiFlatData,subst_repeatedCount]
  rw [← row_body_at]
  exact (Prf.eqTrans (row_entry _ _ _ _) (xi_rows_at _ _ _ _ _ _ _ _)).eqSymm

#print axioms xi_rows_at
#print axioms xi_rows_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
