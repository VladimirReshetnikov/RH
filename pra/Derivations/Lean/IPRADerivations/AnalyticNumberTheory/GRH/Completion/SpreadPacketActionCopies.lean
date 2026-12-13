import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionProduct

/-! Replicate an action with arbitrary positive multiplicity. Only the class index is enlarged. The group labels and both label programs stay unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open SpreadRestriction (image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copies (r : PTm 2) (τ : PTm 1) : PTm 2 :=
  inst2 (lift r) (var 0) (pairT (inst1 τ (sndT (var 1))) (var 1))

theorem copies_at (r : PTm 2) (τ : PTm 1) (K i g y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 τ y ≐ K) :
    Γ ⊢[PRAAx] inst2 (copies r τ) i (pairT g y) ≐
      inst2 (lift r) i (pairT K (pairT g y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g y] (copies r τ) ≐ _
  simp only [copies,subst_inst2,subst_pairT,subst_inst1,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair,d] using [subst_inst2,subst_inst1]

theorem copies_composes (r : PTm 2) (τ : PTm 1) (K C g h u y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 τ y ≐ K) (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] composes r C g h u y) :
    Γ ⊢[PRAAx] composes (copies r τ) (K*C) g h u y := by
  unfold composes
  ipra_enter [hi] with [d,hk,e] using [subst_inst1,subst_composes]
  ipra_scope i sh Δ shifting [g,h,u,y,K]
  have a := coordinates r K' (pairT g' y') i hk
  have b := compose_at r _ _ _ _ _ _ _ hk hi e
  refine (copies_at r τ _ i h' _ d).eqTrans ((lift_at r _ _ _).eqTrans ?_)
  have c := (congrInst2 (copies r τ) (copies_at r τ _ i g' _ d) (.eqRefl (pairT u' y'))).eqTrans
    ((copies_at r τ _ _ _ _ d).eqTrans (lift_at r _ _ _))
  exact (congrAdd (congrMul b (.eqRefl _)) a.andE₂.eqSymm).eqTrans c.eqSymm

theorem copies_laws (r p q : PTm 2) (τ : PTm 1) (G K C y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 τ y ≐ K) (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] laws r p q G C y) :
    Γ ⊢[PRAAx] laws (copies r τ) p q G (K*C) y := by
  unfold laws
  refine .andI ?_ ?_
  · unfold neutral
    ipra_enter [hi] with [d,hk,e] using [subst_inst1,subst_laws]
    have a := neutral_at _ _ _ _ e.andE₁ (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hk) hi)
    refine (copies_at _ _ _ _ _ _ d).eqTrans ((lift_at _ _ _ _).eqTrans ?_)
    exact (congrAdd (congrMul a (.eqRefl _)) (.eqRefl _)).eqTrans (join _ _ hk)
  ipra_enter [hg] with [d,hk,e] using [subst_inst1,subst_laws,subst_law]
  have t := law_at _ _ _ _ _ _ _ e hg
  refine .andI t.andE₁ (.andI ?_ ?_)
  · unfold boundedRange
    ipra_enter [hi] with [d,hk,t] using [subst_inst1,subst_law]
    have a := range_at _ _ _ _ t.andE₂.andE₁ (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hk) hi)
    exact lt_congr (copies_at _ _ _ _ _ _ d).eqSymm (.eqRefl _) (lift_bound _ _ _ _ _ hk a)
  · unfold division
    ipra_enter [hu] with [d,hk,t] using [subst_inst1,subst_law,subst_composes]
    exact copies_composes _ _ _ _ _ _ _ _ d hk (division_at _ _ _ _ _ _ _ t.andE₂.andE₂ hu)

#print axioms copies_at
#print axioms copies_composes
#print axioms copies_laws

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
