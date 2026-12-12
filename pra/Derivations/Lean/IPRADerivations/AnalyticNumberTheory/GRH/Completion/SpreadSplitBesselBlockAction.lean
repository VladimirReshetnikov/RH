import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTranslateProduct

/-! Right translation on the split group acts on each fibre
of an arbitrary product. The extra parameter can carry the
other prime and the selected representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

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

theorem block_successive (f : PTm 2) (C G u g k m : PTm n)
    (hp : Γ ⊢[PRAAx] le one G) :
    let b := pairT G u
    (Γ ⊢[PRAAx] boundedRange f G (pairT g b)) →
    (Γ ⊢[PRAAx] successive f G (pairT g b) (pairT k b) (pairT m b)) →
    (Γ ⊢[PRAAx] successive (onBlocks f) (C*G) (pairT g b) (pairT k b) (pairT m b)) := by
  dsimp only
  intro r h
  unfold successive
  ipra_enter [_hi] with [hp,r,h] using [subst_boundedRange,subst_successive]
  have e := successive_at h (div_mod_at (x := var 0) (Common.pos_of_one_le hp)).andE₂
  exact (on_blocks f _ _ _ _).eqTrans
    ((congrAdd (.eqRefl _) e).eqTrans (twice f f _ _ _ _ _ hp r).eqSymm)

def blockData (p N s y : PTm n) := pairT (survivors p N s) (pairT (parameters p N s) y)
ipra_subst blockData

theorem block_action (p N s C y : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    Γ ⊢[PRAAx] rowAction (onBlocks translate) (onBlocks reverseTranslate)
      G (C*G) (parameters p N s) (blockData p N s y) := by
  dsimp only
  unfold rowAction actionRow blockData
  ipra_enter [hg] with [f] using [subst_field,subst_survivors,subst_contract,subst_parameters,
    subst_successive]
  have hp := nonempty _ _ (Syn.shift s) f
  have a := translation_perm _ _ _ _
    (survivors (Syn.shift p) (Syn.shift N) (Syn.shift s)) (Syn.shift y) f hg
  refine .andI (block_perm _ _ _ _ _ _ hp a) ?_
  ipra_enter [hk] with [f,hg,hp,a] using [subst_field,subst_survivors,subst_contract,
    subst_key,subst_parameters,subst_successive]
  exact block_successive _ _ _ _ _ _ _ hp a.andE₁ (successive_translations _ _ _ _ _ _ _ f hg hk)

#print axioms block_successive
#print axioms block_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
