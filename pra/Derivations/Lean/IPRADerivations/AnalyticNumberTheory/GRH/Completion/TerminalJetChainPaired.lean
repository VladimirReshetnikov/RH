import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainSingleCharge

/-! For paired variable labels the row charge vector is obtained by
projecting the first coordinate of each of the N labels. The resulting
charge of a factor is the sum over its recorded list of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingKronecker (weightedLabels weighted_labels_body_at)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow subst_rowLabelsBelow row_labels_below_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectedBody : PTm 2 := entry (var 1) (fstT (var 0))
def rowCharges (Z N : PTm n) := sequence projectedBody N Z
ipra_subst rowCharges

theorem row_charges_at (Z N r j : PTm n) (hj : Γ ⊢[PRAAx] lt (pairT r j) N) :
    Γ ⊢[PRAAx] entry (rowCharges Z N) (pairT r j) ≐ entry Z r := by
  refine (sequence_decode projectedBody hj).eqTrans ?_
  simp only [projectedBody,inst2,subst_entry,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact entry_congr (.eqRefl _) (fst_pair _ _)

theorem paired_weight (Z N E R m r j : PTm n) (p : Γ ⊢[PRAAx] pairedPrefix E R m)
    (h : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (rowCharges Z N) (cell E r j) ≐ entry Z (entry R r) :=
  (entry_congr (.eqRefl _) (paired_prefix_at _ _ _ _ _ p hr hj)).eqTrans
    (row_charges_at _ _ _ _ (row_labels_below_at _ _ _ _ _ h hr hj))

theorem paired_uniform (Z N E R m : PTm n) (p : Γ ⊢[PRAAx] pairedPrefix E R m)
    (h : Γ ⊢[PRAAx] rowLabelsBelow R m N) :
    Γ ⊢[PRAAx] uniformRows (rowCharges Z N) E m := by
  unfold uniformRows uniformRow
  ipra_enter [hr,hj] with [p,h] using [subst_pairedPrefix,subst_rowLabelsBelow,subst_rowCharges]
  exact (paired_weight _ _ _ _ _ _ _ p h hr hj).eqTrans
    (paired_weight _ _ _ _ _ _ _ p h hr (le_trans (Common.one_le_succ _) hj)).eqSymm

theorem paired_sum (Z N E R m : PTm n) (p : Γ ⊢[PRAAx] pairedPrefix E R m)
    (h : Γ ⊢[PRAAx] rowLabelsBelow R m N) :
    Γ ⊢[PRAAx] rowSum (rowCharges Z N) E m ≐ weightedLabels labelWeight R Z m := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [p,h] using [subst_pairedPrefix,subst_rowLabelsBelow,subst_rowCharges,subst_pairT]
  refine (row_at _ _ _).eqTrans ?_
  refine (paired_weight _ _ _ _ _ _ _ p h hi (le_trans (Common.one_le_succ _) hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (weighted_labels_body_at _ _ _ _).eqSymm
  rw [label_at]
  exact .eqRefl _

#print axioms row_charges_at
#print axioms paired_weight
#print axioms paired_uniform
#print axioms paired_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
