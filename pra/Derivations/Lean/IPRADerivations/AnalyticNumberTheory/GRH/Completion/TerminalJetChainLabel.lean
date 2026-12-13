import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCharges
import IPRADerivations.Foundations.RuntimePermutationSums

/-! A charge is attached to each variable label. A determinant word
selects one entry in each row. If the charge is constant along that
row the total is independent of the selected permutation. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit digit_bound horizon permutationBit retained_bound retained_valid checker_reflection count)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (permutation_sum reader_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialDeterminant (wordCode)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at)
open TerminalFillingKronecker (weightOfLabel weightedLabels weighted_labels_body_at weightedCounts)
open private weightedCountsBody weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labelWeight : PTm 2 := entry (var 1) (var 0)

theorem label_at (C i : PTm n) : inst2 labelWeight i C = entry C i := by
  simp only [labelWeight,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem charge_weights (C A n' : PTm n) :
    Γ ⊢[PRAAx] charge C A n' ≐ weightedCounts labelWeight A C n' := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_i] using [subst_pairT]
  refine (charge_at _ _ _).eqTrans (Prf.eqTrans ?_ (weighted_counts_body_at _ _ _ _).eqSymm)
  rw [label_at]
  exact mul_comm _ _

def uniformRow (C E m r : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (Syn.shift C) (cell (Syn.shift E) (Syn.shift r) (var 0)) ≐
    entry (Syn.shift C) (cell (Syn.shift E) (Syn.shift r) zero))
ipra_subst uniformRow [Syn.subst_shift,Syn.shift_subst]

def uniformRows (C E m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  uniformRow (Syn.shift C) (Syn.shift E) (Syn.shift m) (var 0))
ipra_subst uniformRows [Syn.subst_shift,Syn.shift_subst]

theorem uniform_at (C E m r j : PTm n) (h : Γ ⊢[PRAAx] uniformRows C E m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry C (cell E r j) ≐ entry C (cell E r zero) := by
  have e : Γ ⊢[PRAAx] uniformRow C E m r := by
    ipra_elim h at r with [hr] using [uniformRows,subst_uniformRow]
  ipra_elim e at j with [hj] using [uniformRow,subst_entry,subst_cell]

def rowsBody : PTm 2 := entry (fstT (var 1)) (cell (sndT (var 1)) (var 0) zero)
def rowSum (C E m : PTm n) := ap2 (sumF rowsBody) m (pairT C E)
ipra_subst rowSum

theorem row_at (C E i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowsBody i (pairT C E) ≐ entry C (cell E i zero) := by
  simp only [rowsBody,inst2,subst_entry,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_rw [fst_pair C E,snd_pair C E] using [subst_entry,subst_cell]

theorem word_charge (C E m W : PTm n) (h : Γ ⊢[PRAAx] uniformRows C E m)
    (hw : Γ ⊢[PRAAx] lt W (horizon m)) (hp : Γ ⊢[PRAAx] permutationBit m W ≐ one) :
    Γ ⊢[PRAAx] weightedLabels labelWeight (selectedLabelWord E m W m) C m ≐ rowSum C E m := by
  refine Prf.eqTrans ?_ (permutation_sum rowsBody m W (pairT C E) hw hp)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_pairT,subst_selectedLabelWord,subst_uniformRows,
    LeanProofs.IPRA.Foundations.RuntimePermutationSums.subst_data]
  refine (weighted_labels_body_at _ _ _ _).eqTrans ?_
  rw [label_at]
  refine (entry_congr (.eqRefl _) (selected_label_at _ _ _ _ _ hi)).eqTrans ?_
  exact (uniform_at _ _ _ _ _ h (digit_bound _ _ _ hi) hi).eqTrans
    ((row_at _ _ _).eqSymm.eqTrans (reader_at _ _ _ _ _).eqSymm)

theorem retained_charge (C E m t : PTm n) (h : Γ ⊢[PRAAx] uniformRows C E m)
    (ht : Γ ⊢[PRAAx] lt t (count m)) :
    Γ ⊢[PRAAx] weightedLabels labelWeight (selectedLabelWord E m (wordCode m t) m) C m ≐
      rowSum C E m :=
  word_charge _ _ _ _ h (retained_bound m t ht) ((checker_reflection _ _).iffMpr (retained_valid _ _ ht))

#print axioms charge_weights
#print axioms uniform_at
#print axioms row_at
#print axioms word_charge
#print axioms retained_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
