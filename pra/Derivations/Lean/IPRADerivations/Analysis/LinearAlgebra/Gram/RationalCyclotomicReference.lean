import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicPermutations

/-! # Factor the rotated reference rows through the residue classes -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalRowLookup

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j N a : PTm n}

/-- Row i reads the coordinate with index i mod s. -/
def residues (h s : PTm n) := sequence (rem (var 0) (var 1)) (h+s) s

/-- Row j reads the rotation of the representative h+j. -/
def rotatedRefs (h s a : PTm n) :=
  sequence (entry (fstT (var 1)) (sndT (var 1) + var 0)) s (pairT (rotate (h+s) a) h)

ipra_subst residues [subst_sequence]
ipra_subst rotatedRefs [subst_sequence,subst_pairT,subst_rotate]

theorem residues_at (hi : Γ ⊢[PRAAx] lt i (h+s)) :
    Γ ⊢[PRAAx] entry (residues h s) i ≐ rem i s := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact Prf.eqRefl _

theorem rotated_at (h a : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (rotatedRefs h s a) i ≐ entry (rotate (h+s) a) (h+i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,subst_entry,subst_fstT,subst_sndT,PTm.subst_add,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair (rotate (h+s) a) h,snd_pair (rotate (h+s) a) h] using [subst_entry]

theorem forward_index (a : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) :
    Γ ⊢[PRAAx] entry (rotatedRefs h s a) (entry (residues h s) i) ≐
      entry (rotate (h+s) a) (entry (refs h s) i) := by
  ipra_rw [residues_at hi,ref_at hi] using [subst_entry]
  exact rotated_at _ _ (div_mod_at (Common.pos_of_one_le hs)).andE₂

theorem reference_product_at (a : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) (hj : Γ ⊢[PRAAx] lt j (h+s)) :
    let U := selection (residues h s) (h+s) s
    let V := selection (rotatedRefs h s a) s (h+s)
    let H := selection (rotate (h+s) a) (h+s) (h+s)
    Γ ⊢[PRAAx] rationalEq (cell (matMul U V (h+s) s (h+s)) i j)
      (cell (rows (refs h s) H (h+s) (h+s)) i j) := by
  intro U V H
  have small := (div_mod_at (x := i) (Common.pos_of_one_le hs)).andE₂
  have fit := lt_congr (residues_at hi).eqSymm (.eqRefl _) small
  have high : Γ ⊢[PRAAx] lt (entry (refs h s) i) (h+s) := by ipra_le! with [small,ref_at hi]
  refine rationalEq_trans (selected_at V hi fit hj) (rationalEq_of_eq ?_)
  exact (rows_at _ _ fit hj).eqTrans ((cell_congr (.eqRefl _) (forward_index a hs hi) (.eqRefl _)).eqTrans
    ((rows_at (refs h s) H hi hj).eqTrans (rows_at _ _ high hj)).eqSymm)

theorem reference_product (h a : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    let U := selection (residues h s) (h+s) s
    let V := selection (rotatedRefs h s a) s (h+s)
    let H := selection (rotate (h+s) a) (h+s) (h+s)
    Γ ⊢[PRAAx] matEq (matMul U V (h+s) s (h+s)) (rows (refs h s) H (h+s) (h+s)) (h+s) (h+s) := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hs] using [subst_rationalEq,subst_cell,subst_matMul,subst_selection,
    subst_rows,subst_refs,subst_rotate,subst_residues,subst_rotatedRefs]
  exact reference_product_at _ hs hi hj

#print axioms reference_product

end LeanProofs.IPRA.Analysis.RationalCyclotomic
