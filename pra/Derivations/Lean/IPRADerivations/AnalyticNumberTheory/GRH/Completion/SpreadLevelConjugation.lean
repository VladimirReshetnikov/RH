import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelProduct

/-! The inclusion of either level commutes with conjugation because
the other action fixes the identity. The range condition is already
part of the conjugation permutation test. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange range_at subst_boundedRange)
open SpreadRestriction (intertwines conjugates actionAt subst_actionAt subst_conjugates)
open SpreadClassPairing (central subst_central)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserves (p : PTm 2) (A G t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ boundedRange p (Syn.shift A) (pairT (var 0) (Syn.shift t)))

def fixesOne (p : PTm 2) (G t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ inst2 p zero (pairT (var 0) (Syn.shift t)) ≐ zero)

ipra_subst preserves [Syn.subst_shift,Syn.shift_subst]
ipra_subst fixesOne [Syn.subst_shift,Syn.shift_subst]

theorem range (X p r : PTm 2) (A G x y : PTm n) (h : Γ ⊢[PRAAx] central X p r A G x y) :
    Γ ⊢[PRAAx] preserves p A G (pairT x y) := by
  unfold preserves
  ipra_enter [ha] using [subst_boundedRange]
  exact (h.allOpen.wk.impE ha).andE₁.andE₁

theorem acted (p : PTm 2) (A G t i a : PTm n)
    (r : Γ ⊢[PRAAx] preserves p A G t)
    (hi : Γ ⊢[PRAAx] lt i A) (ha : Γ ⊢[PRAAx] lt a G) :
    Γ ⊢[PRAAx] lt (inst2 p i (pairT a t)) A := by
  refine range_at _ _ _ _ ?_ hi
  ipra_elim r at a with [ha] using [preserves]

theorem fixed (p : PTm 2) (G t a : PTm n)
    (h : Γ ⊢[PRAAx] fixesOne p G t) (ha : Γ ⊢[PRAAx] lt a G) :
    Γ ⊢[PRAAx] inst2 p zero (pairT a t) ≐ zero := by
  ipra_elim h at a with [ha] using [fixesOne]

theorem first_action (p q : PTm 2) (A B G t u v : PTm n)
    (hb : Γ ⊢[PRAAx] le one B)
    (r : Γ ⊢[PRAAx] preserves p A G t) (h : Γ ⊢[PRAAx] fixesOne q G u) :
    Γ ⊢[PRAAx] intertwines p (product p q) first A G t (pairT (data B t u) v) B := by
  unfold intertwines
  ipra_enter [hi] with [r,h,hb] using [subst_preserves,subst_fixesOne,subst_conjugates,subst_data]
  ipra_scope i sh Δ shifting [B,t,u,v]
  unfold conjugates
  ipra_enter [ha] with [hi,hb,r,h] using [subst_actionAt,subst_data,subst_preserves,subst_fixesOne]
  ipra_scope a sh2 Δ2 shifting [B',t',u',v',i]
  have k := acted _ _ _ _ _ _ r hi ha
  have e := product_at p q B'' t'' u'' v'' a i' zero hb hb
  refine .andI k ?_
  rw [first_at,first_at]
  exact (congrAdd (.eqRefl _) (fixed _ _ _ _ h ha).eqSymm).eqTrans e.eqSymm

theorem second_action (p q : PTm 2) (B G t u v : PTm n)
    (hb : Γ ⊢[PRAAx] le one B)
    (r : Γ ⊢[PRAAx] preserves q B G u) (h : Γ ⊢[PRAAx] fixesOne p G t) :
    Γ ⊢[PRAAx] intertwines q (product p q) second B G u (pairT (data B t u) v) B := by
  unfold intertwines
  ipra_enter [hj] with [r,h,hb] using [subst_preserves,subst_fixesOne,subst_conjugates,subst_data]
  ipra_scope j sh Δ shifting [B,t,u,v]
  unfold conjugates
  ipra_enter [ha] with [hj,hb,r,h] using [subst_actionAt,subst_data,subst_preserves,subst_fixesOne]
  ipra_scope a sh2 Δ2 shifting [B',t',u',v',j]
  have k := acted _ _ _ _ _ _ r hj ha
  have e := product_at p q B'' t'' u'' v'' a zero j' hb hj
  refine .andI k ?_
  rw [second_at,second_at]
  exact (congrAdd (congrMul (fixed _ _ _ _ h ha).eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans e.eqSymm

#print axioms first_action
#print axioms second_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct
