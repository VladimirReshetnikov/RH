import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicReference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicTables

/-! # The trace of a cyclotomic shift is a difference of two rotation traces -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalRowLookup

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open RationalDivision (subtract)
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j N a : PTm n}

theorem period_factor (s' : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] h+s ≐ s*(m+one) :=
  (congrAdd s' (.eqRefl _)).eqTrans (by ipra_ring)

theorem rotated_value (h a : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (rotatedRefs h s a) i ≐ rem (h+i+a) (h+s) :=
  (rotated_at h a hi).eqTrans (rotate_at _ (by ipra_le! with [hi]))

theorem rotated_bound (h a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] lt (entry (rotatedRefs h s a) i) (h+s) :=
  lt_congr (rotated_value h a hi).eqSymm (.eqRefl _) (div_mod_at (cycle_pos h hs)).andE₂

theorem reverse_index (a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (residues h s) (entry (rotatedRefs h s a) i) ≐ entry (rotate s a) i := by
  have pos := Common.pos_of_one_le hs
  have e := (add_assoc h i a).eqTrans (congrAdd hm (.eqRefl _))
  refine (residues_at (rotated_bound h a hs hi)).eqTrans ?_
  exact (congrAp2 remF (rotated_value h a hi) (.eqRefl _)).eqTrans
    ((Division.rem_rem_of_mul pos (cycle_pos h hs) (period_factor hm)).eqTrans
      ((congrAp2 remF e (.eqRefl _)).eqTrans ((rem_add_mul pos _ _).eqTrans (rotate_at a hi).eqSymm)))

theorem residue_product_at (a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s) :
    let U := selection (residues h s) (h+s) s
    let V := selection (rotatedRefs h s a) s (h+s)
    Γ ⊢[PRAAx] rationalEq (cell (matMul V U s (h+s) s) i j)
      (cell (selection (rotate s a) s s) i j) := by
  intro U V
  have fit := rotated_bound h a hs hi
  refine rationalEq_trans (selected_at U hi fit hj) (rationalEq_of_eq ?_)
  exact (rows_at _ _ fit hj).eqTrans ((cell_congr (.eqRefl _) (reverse_index a hs hm hi) (.eqRefl _)).eqTrans
    (rows_at _ _ hi hj).eqSymm)

theorem residue_product (a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    let U := selection (residues h s) (h+s) s
    let V := selection (rotatedRefs h s a) s (h+s)
    Γ ⊢[PRAAx] matEq (matMul V U s (h+s) s) (selection (rotate s a) s s) s s := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hs,hm] using [subst_rationalEq,subst_cell,subst_matMul,subst_selection,
    subst_rotate,subst_residues,subst_rotatedRefs]
  exact residue_product_at _ hs hm hi hj

def rotationTrace (N a : PTm n) := matTrace (selection (rotate N a) N N) N

ipra_subst rotationTrace [RationalMatrixTraceAndProjectors.subst_matTrace,subst_selection,subst_rotate]

theorem reference_trace (a : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    let H := selection (rotate (h+s) a) (h+s) (h+s)
    Γ ⊢[PRAAx] matTrace (rows (refs h s) H (h+s) (h+s)) (h+s) ≐ rotationTrace s a :=
  (matTrace_congr_matEq (reference_product h a hs)).eqSymm.eqTrans
    ((matTrace_mul_cyclic _ _ (h+s) s).eqTrans (matTrace_congr_matEq (residue_product a hs hm)))

theorem shift_trace (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    let a := inverseIndex (h+s) t
    Γ ⊢[PRAAx] matTrace (shiftMatrix h s t) h ≐ subtract (rotationTrace (h+s) a) (rotationTrace s a) :=
  (induced_trace (ref_valid hs hm) (rotate_ok _ hs hm).andE₁).eqTrans
    (RationalDivision.subtract_congr (.eqRefl _) (reference_trace _ hs hm))

#print axioms reference_trace
#print axioms shift_trace

end LeanProofs.IPRA.Analysis.RationalCyclotomic
