import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPrograms

/-! Right translation and conjugation both permute the full
survivor interval. Reading a translated index recovers the
ordinary product in the original tuple encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conjugation_perm (p N s g y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] contract conjugate reverseConjugate (survivors p N s)
      (pairT g (pairT (parameters p N s) y)) := by
  have h := word_belongs _ _ _ _ f hg
  have k := inverse_belongs _ _ _ _ f h
  have l := left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₁ h.andE₂
  have r := right_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₂
  exact permutation_of_pair _ _ _ _ _ _ _ _ _ _ f h k k h l l r r
    (conjugate_program _ _ _ _ _) (reverse_program _ _ _ _ _)

theorem translation_perm (p N s g i y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] contract translate reverseTranslate (survivors p N s)
      (pairT g (pairT i (pairT (parameters p N s) y))) := by
  have h := word_belongs _ _ _ _ f hg
  have k := inverse_belongs _ _ _ _ f h
  have u := unit_belongs _ _ s f
  have e := left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ u.andE₁
  have l := left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₁ h.andE₂
  have r := right_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₂
  exact permutation_of_pair _ _ _ _ _ _ _ _ _ _ f u h u k e r e l
    (translate_program _ _ _ _ _ _) (undo_program _ _ _ _ _ _)

theorem word_congr (p N s : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] groupWord p N s i ≐ groupWord p N s j := by
  ipra_rw [h] using [subst_groupWord]

theorem translate_read (p N s g i y j : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hj : Γ ⊢[PRAAx] lt j (survivors p N s)) :
    let t := inst2 translate j (pairT g (pairT i (pairT (parameters p N s) y)))
    Γ ⊢[PRAAx] groupWord p N s t ≐ product p N s (groupWord p N s j) (groupWord p N s g) := by
  have h := word_belongs _ _ _ _ f hg
  have k := word_belongs _ _ _ _ f hj
  have e := run _ _ _ _ _ _ _ j (translate_program (Γ := Γ) p N s g i y)
  have v := transport_read _ _ _ _ _ _ f (unit_belongs _ _ _ f) h hj
  exact (word_congr _ _ _ e).eqTrans (v.andE₂.eqTrans
    (product_congr _ _ _ (left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ k.andE₁) (.eqRefl _)))

#print axioms conjugation_perm
#print axioms translation_perm
#print axioms translate_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
