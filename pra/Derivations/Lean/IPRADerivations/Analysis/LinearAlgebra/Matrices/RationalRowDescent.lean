import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowQuotient

/-! # Descend a row map to differences from class representatives -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (subtract rationalEq_trans rationalEq_of_eq subtract_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R h s i j k : PTm n}

private def composite : PTm 2 := entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def through (F R h : PTm n) := sequence composite h (pairT F R)

def induced (F R h s : PTm n) := difference F (through F R h) h s h

def compatible (F R h s : PTm n) :=
  valid F (h+s) (h+s) ⋏ Fm.all (lt (var 0) (Syn.shift h) ⟶
    entry (Syn.shift R) (entry (Syn.shift F) (var 0)) ≐
    entry (Syn.shift R) (entry (Syn.shift F) (entry (Syn.shift R) (var 0))))

ipra_subst through [subst_sequence,subst_pairT]
ipra_subst induced [subst_difference,subst_through]
ipra_subst compatible [Syn.subst_shift,Syn.shift_subst,subst_valid,subst_entry]

theorem through_at (F R : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (through F R h) i ≐ entry F (entry R i) := by
  refine (sequence_decode composite hi).eqTrans ?_
  simp only [inst2,composite,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair F R,snd_pair F R] using [subst_entry]

theorem same_reference (ok : Γ ⊢[PRAAx] compatible F R h s) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry R (entry F i) ≐ entry R (entry F (entry R i)) := by
  ipra_elim ok.andE₂ at i with [hi] using [subst_entry]

theorem induced_integer (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] compatible F R h s) :
    Γ ⊢[PRAAx] integerRect (induced F R h s) h h := by
  apply integer_difference
  · ipra_enter [hi] with [ok] using [valid,subst_entry,subst_compatible]
    exact valid_at ok.andE₁ (lt_of_lt_of_le hi (le_add_right _ _))
  · ipra_enter [hi] with [rep,ok] using [valid,subst_entry,subst_through,subst_representatives,
      subst_compatible]
    ipra_scope _ sh _
    ipra_rw [through_at (sh F) (sh R) hi]
    exact valid_at ok.andE₁ (representative rep (lt_of_lt_of_le hi (le_add_right _ _))).andE₂.andE₁

theorem induced_at (X : PTm n) (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] compatible F R h s)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (induced F R h s) (coordinates R X h k) h h k) i j)
      (subtract (cell X (entry F i) j) (cell X (entry F (entry R i)) j)) := by
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have left := valid_at ok.andE₁ ext
  have right := valid_at ok.andE₁ (representative rep ext).andE₂.andE₁
  have next := through_at F R hi
  have fit := lt_congr next.eqSymm (.eqRefl _) right
  refine rationalEq_trans (difference_at _ h s hi hj left fit) ?_
  have eq := same_reference ok hi
  ipra_rw [next,padded_at X rep left hj,padded_at X rep right hj,eq] using
    [RationalArgmin.subst_rationalEq,RationalDivision.subst_subtract,
      GaussianPolynomialDeterminantTerms.subst_cell]
  exact cancel_reference _ _ _

#print axioms induced_integer
#print axioms induced_at

end LeanProofs.IPRA.Analysis.RationalRowLookup
