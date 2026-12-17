import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowDescent

/-! # Images of standard columns in the quotient by constant vectors -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (subtract_congr subtract_zero_right rationalEq_trans rationalEq_of_eq
  rationalEq_recode)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off colOfMat_at)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R h s i t u m : PTm n}

def image (R h s t : PTm n) := coordinates R (stdCol (h+s) t) h one

def moves (F m t u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    (entry (Syn.shift F) (var 0) ≐ Syn.shift t ⟶ var 0 ≐ Syn.shift u) ⋏
    (var 0 ≐ Syn.shift u ⟶ entry (Syn.shift F) (var 0) ≐ Syn.shift t))

ipra_subst image [subst_coordinates,subst_stdCol]
ipra_subst moves [Syn.subst_shift,Syn.shift_subst,subst_entry]

theorem moved_cell (ok : Γ ⊢[PRAAx] valid F m m) (p : Γ ⊢[PRAAx] moves F m t u)
    (hi : Γ ⊢[PRAAx] lt i m) (ht : Γ ⊢[PRAAx] lt t m) (hu : Γ ⊢[PRAAx] lt u m) :
    Γ ⊢[PRAAx] cell (stdCol m t) (entry F i) zero ≐ cell (stdCol m u) i zero := by
  have iff' : Γ ⊢[PRAAx] (entry F i ≐ t ⟶ i ≐ u) ⋏ (i ≐ u ⟶ entry F i ≐ t) := by
    ipra_elim p at i with [hi] using [moves,subst_entry]
  have fit := valid_at ok hi
  ipra_rcases eq_or_ne i u as hit | miss with [hi,ht,hu,fit,iff']
  · exact (stdCol_diag _ _ _ fit ht (iff'.andE₂.impE hit)).eqTrans (stdCol_diag _ _ _ hi hu hit).eqSymm
  have off := Prf.impI (miss.wk.impE (iff'.andE₁.wk.impE Prf.hyp0))
  exact (stdCol_off _ _ _ fit ht off).eqTrans (stdCol_off _ _ _ hi hu miss).eqSymm

theorem image_low_at (rep : Γ ⊢[PRAAx] representatives R h s)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] rationalEq (cell (image R h s t) i zero) (cell (stdCol h t) i zero) := by
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have bound := lt_of_lt_of_le ht (le_add_right h s)
  have ref := representative rep ext
  have off := stdCol_off _ _ _ ref.andE₂.andE₁ bound
    (.impI ((Common.ne_of_lt (lt_of_lt_of_le ht ref.andE₁).wk).impE Prf.hyp0.eqSymm))
  have same : Γ ⊢[PRAAx] cell (stdCol (h+s) t) i zero ≐ cell (stdCol h t) i zero := by
    ipra_rcases eq_or_ne i t as hit | miss with [hi,ht,ext,bound]
    · exact (stdCol_diag _ _ _ ext bound hit).eqTrans (stdCol_diag _ _ _ hi ht hit).eqSymm
    exact (stdCol_off _ _ _ ext bound miss).eqTrans (stdCol_off _ _ _ hi ht miss).eqSymm
  exact rationalEq_trans (rationalEq_of_eq ((coordinates_at R _ hi (le_refl one)).eqTrans
    ((subtract_congr same off).eqTrans (subtract_zero_right _)))) (rationalEq_recode _)

theorem image_low (rep : Γ ⊢[PRAAx] representatives R h s) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] matEq (image R h s t) (stdCol h t) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [rep,ht] using [subst_matEq,subst_cell,subst_rationalEq,subst_image,
    subst_stdCol,subst_representatives]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact image_low_at rep ht hi

theorem move_image (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] compatible F R h s) (p : Γ ⊢[PRAAx] moves F (h+s) t u)
    (ht : Γ ⊢[PRAAx] lt t (h+s)) (hu : Γ ⊢[PRAAx] lt u (h+s)) :
    Γ ⊢[PRAAx] matEq (matMul (induced F R h s) (image R h s t) h h one) (image R h s u) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [rep,ok,p,ht,hu] using [subst_cell,subst_rationalEq,subst_image,
    subst_induced,subst_matMul,subst_representatives,subst_compatible,subst_moves]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  ipra_scope [_,_] sh _
  have ext := lt_of_lt_of_le hi (le_add_right _ (sh s))
  have left := moved_cell ok.andE₁ p ext ht hu
  have right := moved_cell ok.andE₁ p (representative rep ext).andE₂.andE₁ ht hu
  exact rationalEq_trans (induced_at _ rep ok hi (le_refl one))
    (rationalEq_of_eq ((subtract_congr left right).eqTrans (coordinates_at _ _ hi (le_refl one)).eqSymm))

#print axioms image_low
#print axioms move_image

end LeanProofs.IPRA.Analysis.RationalRowLookup
