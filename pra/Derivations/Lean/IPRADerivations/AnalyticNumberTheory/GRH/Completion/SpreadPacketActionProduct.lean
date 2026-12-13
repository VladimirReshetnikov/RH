import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionJointCompose

/-! The combined programs satisfy the full class laws on a product of groups. A separate radix for the class set lets the same result propagate actions with arbitrary multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (subst_boundedLeftInverse)
open GaussianRationalPermutationSum (subst_boundedRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem joint_law (r s p q u v : PTm 2) (δ β : PTm 1) (G H C D g y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (a : Γ ⊢[PRAAx] law r p u G C (quo g H) y)
    (e : Γ ⊢[PRAAx] law s q v H D (rem g H) y) :
    Γ ⊢[PRAAx] law (joint r s δ β) (joint p q β β) (joint u v β β) (G*H) (C*D) g y := by
  refine .andI (joint_inverse p q u v β _ _ _ _ b hh a.andE₁ e.andE₁)
    (.andI (joint_range r s δ β _ _ _ _ _ d b hd a.andE₂.andE₁ e.andE₂.andE₁) ?_)
  unfold division
  ipra_enter [hi] with [a,e,d,b,hd,hh] using [subst_law,subst_inst1,subst_composes,
    quo,rem,subst_ap2]
  have h := split _ _ _ hh hi
  exact joint_composes r s p q v δ β _ _ _ _ _ _ d b hd hh e.andE₂.andE₁ e.andE₁
    (division_at _ _ _ _ _ _ _ a.andE₂.andE₂ h.andE₁)
    (division_at _ _ _ _ _ _ _ e.andE₂.andE₂ h.andE₂)

theorem product (r s p q u v : PTm 2) (δ β : PTm 1) (G H C D y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (a : Γ ⊢[PRAAx] laws r p u G C y) (e : Γ ⊢[PRAAx] laws s q v H D y) :
    Γ ⊢[PRAAx] laws (joint r s δ β) (joint p q β β) (joint u v β β) (G*H) (C*D) y := by
  unfold laws
  refine .andI (joint_neutral _ _ _ _ _ _ _ _ d b hd a.andE₁ e.andE₁) ?_
  ipra_enter [hg] with [a,e,d,b,hd,hh] using [subst_laws,subst_inst1,subst_law]
  have h := split _ _ _ hh hg
  exact joint_law _ _ _ _ _ _ _ _ _ _ _ _ _ _ d b hd hh
    (law_at _ _ _ _ _ _ _ a h.andE₁) (law_at _ _ _ _ _ _ _ e h.andE₂)

#print axioms joint_law
#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
