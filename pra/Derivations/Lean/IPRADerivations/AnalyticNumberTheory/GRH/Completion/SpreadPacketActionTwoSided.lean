import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLevels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameReindex

/-! Recover the full permutation contract for a pair of residual groups. Both directions will be needed when averaging a level kernel over the address group. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (contract boundedRange inverseLaw)
open HeckeColengthFiniteInvolution (boundedLeftInverse)
open SpreadSingular (field survivors subst_field subst_survivors word_belongs word_rank
  inverse_belongs product_congr product_assoc rank_congr rank_word left_inverse left_identity nonempty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem contract_of_inverse (r s : PTm 2) (N x : PTm n)
    (a : Γ ⊢[PRAAx] boundedLeftInverse r s N x) (b : Γ ⊢[PRAAx] boundedLeftInverse s r N x) :
    Γ ⊢[PRAAx] contract r s N x := by
  unfold contract boundedRange inverseLaw
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [hi]
    exact (a.allOpen.wk.impE hi).andE₁
  · ipra_enter [hi]
    exact (b.allOpen.wk.impE hi).andE₁
  · ipra_enter [hi]
    exact (a.allOpen.wk.impE hi).andE₂
  · ipra_enter [hi]
    exact (b.allOpen.wk.impE hi).andE₂

theorem divide_right (p N s g h : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hh : Γ ⊢[PRAAx] lt h (survivors p N s)) :
    Γ ⊢[PRAAx] divide p N s g (times p N s g h) ≐ h := by
  have a := word_belongs _ _ _ _ f hg
  have b := word_belongs _ _ _ _ f hh
  have l := left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ a.andE₁ a.andE₂
  refine (rank_congr _ _ _ ?_).eqTrans (rank_word _ _ _ _ f hh)
  refine (product_congr _ _ _ (.eqRefl _) (times_read _ _ _ _ _ f hg hh).andE₂).eqTrans ?_
  exact (product_assoc _ _ _ _ _ _ f.andE₁ f.andE₂.andE₁).eqSymm.eqTrans
    ((product_congr _ _ _ l (.eqRefl _)).eqTrans
      (left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ b.andE₁))

theorem undo (ρ : PTm 1) (p N s g y : PTm n)
    (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] boundedLeftInverse (recoverLabel ρ) (difference ρ) (survivors p N s) (pairT g y) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [h,f,hg] using [subst_inst1,subst_field,subst_params,subst_survivors]
  ipra_scope i sh Δ shifting [g]
  have a := recover_at ρ _ _ _ g' i _ h
  refine .andI (lt_congr a.eqSymm (.eqRefl _) (times_read _ _ _ _ _ f hg hi).andE₁) ?_
  exact (congrInst2 (difference ρ) a (.eqRefl _)).eqTrans
    ((difference_at ρ _ _ _ _ _ _ h).eqTrans (divide_right _ _ _ _ _ f hg hi))

theorem label_contract (L : Levels n) (ρ σ : PTm 1) (g y : PTm n)
    (a : Γ ⊢[PRAAx] inst1 ρ y ≐ L.first)
    (b : Γ ⊢[PRAAx] inst1 σ y ≐ L.second)
    (f : Γ ⊢[PRAAx] L.valid) (hg : Γ ⊢[PRAAx] lt g L.order) :
    Γ ⊢[PRAAx] contract (pairDiff ρ σ) (pairRecover ρ σ) L.order (pairT g y) := by
  have e := order_at σ L.q L.M L.t y b
  have w := nonempty _ _ L.t f.andE₂.andE₁
  have h := split _ _ _ w hg
  refine contract_of_inverse _ _ _ _ (law_at _ _ _ _ _ _ _ (L.pair_laws ρ σ y a b f) hg).andE₁ ?_
  exact joint_inverse _ _ _ _ _ _ _ _ _ e w
    (undo ρ L.p L.N L.s _ _ a f.andE₁ h.andE₁) (undo σ L.q L.M L.t _ _ b f.andE₂.andE₁ h.andE₂)

#print axioms contract_of_inverse
#print axioms divide_right
#print axioms undo
#print axioms label_contract

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
