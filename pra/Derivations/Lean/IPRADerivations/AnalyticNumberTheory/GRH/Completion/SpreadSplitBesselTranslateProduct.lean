import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselBlockPerm

/-! Compute the product of two right translations. The order
is fixed by the convention that a selector pulls back rows. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange inverseLaw contract range_at inverse_at
  subst_boundedRange subst_inverseLaw subst_contract)
open SpreadSingular (field subst_field product product_congr product_assoc rank_congr rank_word nonempty)
open SpreadClassMass (key subst_key)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translate_twice (p N s g k a y j : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hk : Γ ⊢[PRAAx] lt k (survivors p N s))
    (hj : Γ ⊢[PRAAx] lt j (survivors p N s)) :
    let z := parameters p N s
    let m := inst2 multiplyLeft k (pairT g z)
    Γ ⊢[PRAAx] inst2 translate j (key m a z y) ≐
      inst2 translate (inst2 translate j (key g a z y)) (key k a z y) := by
  intro z m
  have hm := range_at _ _ _ _ (multiply_perm p N s g f hg).andE₁ hk
  have t := range_at _ _ _ _ (translation_perm p N s g a y f hg).andE₁ hj
  have v := range_at _ _ _ _ (translation_perm p N s k a y f hk).andE₁ t
  have w := range_at _ _ _ _ (translation_perm p N s m a y f hm).andE₁ hj
  have e := (word_congr p N s (multiply_agrees p N s g k f hg hk)).eqTrans
    (translate_read p N s k zero zero g f hk hg)
  have lhs := (translate_read p N s m a y j f hm hj).eqTrans (product_congr p N s (.eqRefl _) e)
  have rhs := (translate_read p N s k a y _ f hk t).eqTrans
    ((product_congr p N s (translate_read p N s g a y j f hg hj) (.eqRefl _)).eqTrans
      (product_assoc p N s _ _ _ f.andE₁ f.andE₂.andE₁))
  exact (rank_word p N s _ f w).eqSymm.eqTrans
    ((rank_congr _ _ _ (lhs.eqTrans rhs.eqSymm)).eqTrans (rank_word p N s _ f v))

theorem successive_translations (p N s g k a y : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let z := parameters p N s
    let m := inst2 multiplyLeft k (pairT g z)
    Γ ⊢[PRAAx] successive translate (survivors p N s) (key g a z y) (key k a z y) (key m a z y) := by
  dsimp only
  unfold successive
  ipra_enter [hj] with [f,hg,hk] using [subst_field,subst_survivors,subst_key,subst_parameters]
  exact translate_twice _ _ _ _ _ _ _ _ f hg hk hj

#print axioms successive_translations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
