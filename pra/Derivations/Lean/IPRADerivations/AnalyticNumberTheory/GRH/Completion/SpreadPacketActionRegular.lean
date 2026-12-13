import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionPrograms

/-! Discharge the class and label action laws for the regular residual group directly from the prime and dimension hypotheses. There is no permutation or matrix assumption on the input programs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadSingular (field survivors subst_field subst_survivors)
open HeckeColengthFiniteInvolution (boundedLeftInverse)
open GaussianRationalPermutationSum (boundedRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divides (ρ : PTm 1) (p N s g y : PTm n)
    (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] boundedLeftInverse (difference ρ) (recoverLabel ρ) (survivors p N s) (pairT g y) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [h,f,hg] using [subst_inst1,subst_field,subst_params,subst_survivors]
  ipra_scope i sh Δ shifting [g,y]
  have a := difference_at ρ _ _ _ g' i _ h
  refine .andI (lt_congr a.eqSymm (.eqRefl _) (divide_read _ _ _ _ _ f hg hi).andE₁) ?_
  exact (congrInst2 (recoverLabel ρ) a (.eqRefl _)).eqTrans
    ((recover_at ρ _ _ _ _ _ _ h).eqTrans (divide_left _ _ _ _ _ f hg hi))

theorem composes_regular (ρ : PTm 1) (p N s g u y : PTm n)
    (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hu : Γ ⊢[PRAAx] lt u (survivors p N s)) :
    Γ ⊢[PRAAx] composes (shiftClass ρ) (survivors p N s) g u
      (inst2 (difference ρ) u (pairT g y)) y := by
  unfold composes
  ipra_enter [hi] with [h,f,hg,hu] using [subst_inst1,subst_params,subst_survivors,subst_field]
  ipra_scope i sh Δ shifting [g,u]
  have a := shift_at ρ _ _ _ i g' _ h
  have b := difference_at ρ _ _ _ g' u' _ h
  have v := congrInst2 (shiftClass ρ) a (Common.congrPairT b (.eqRefl (Syn.shift y)))
  exact (shift_at ρ _ _ _ i u' _ h).eqTrans ((divide_translate _ _ _ _ _ _ f hi hg hu).eqSymm.eqTrans
    ((shift_at ρ _ _ _ _ _ _ h).eqSymm.eqTrans v.eqSymm))

theorem regular (ρ : PTm 1) (p N s y : PTm n)
    (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    Γ ⊢[PRAAx] laws (shiftClass ρ) (difference ρ) (recoverLabel ρ) G G y := by
  dsimp only
  unfold laws
  refine .andI ?_ ?_
  · unfold neutral
    ipra_enter [hi] with [h,f] using [subst_params,subst_inst1,subst_field]
    exact (shift_at ρ _ _ _ _ _ _ h).eqTrans (zero_right _ _ _ _ f hi)
  ipra_enter [hg] with [h,f] using [subst_params,subst_inst1,subst_field,subst_survivors,subst_law]
  refine .andI (divides ρ _ _ _ _ _ h f hg) (.andI ?_ ?_)
  · unfold boundedRange
    ipra_enter [hi] with [h,f,hg] using [subst_params,subst_inst1,subst_field,subst_survivors]
    exact lt_congr (shift_at ρ _ _ _ _ _ _ h).eqSymm (.eqRefl _)
      (times_read _ _ _ _ _ f hi hg).andE₁
  · unfold division
    ipra_enter [hu] with [h,f,hg] using [subst_params,subst_inst1,subst_field,subst_survivors,subst_composes]
    exact composes_regular ρ _ _ _ _ _ _ h f hg hu

#print axioms divides
#print axioms composes_regular
#print axioms regular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
