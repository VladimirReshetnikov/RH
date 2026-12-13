import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionJoint

/-! Recover each component of the divided label after unpacking and invert it in its own group. The same packing gives a bounded class permutation even if class counts differ from group sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem joint_range (r s : PTm 2) (δ β : PTm 1) (C D H g y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] boundedRange r C (pairT (quo g H) y))
    (e : Γ ⊢[PRAAx] boundedRange s D (pairT (rem g H) y)) :
    Γ ⊢[PRAAx] boundedRange (joint r s δ β) (C*D) (pairT g y) := by
  unfold boundedRange
  ipra_enter [hi] with [d,b,hd,a,e] using [subst_inst1,subst_boundedRange,quo,rem,subst_ap2]
  have u := split _ _ _ hd hi
  exact lt_congr (joint_at r s δ β _ _ _ _ _ d b).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (range_at _ _ _ _ a u.andE₁) (range_at _ _ _ _ e u.andE₂))

theorem joint_inverse (r s u v : PTm 2) (β : PTm 1) (G H g y : PTm n)
    (b : Γ ⊢[PRAAx] inst1 β y ≐ H) (hh : Γ ⊢[PRAAx] le one H)
    (a : Γ ⊢[PRAAx] boundedLeftInverse r u G (pairT (quo g H) y))
    (e : Γ ⊢[PRAAx] boundedLeftInverse s v H (pairT (rem g H) y)) :
    Γ ⊢[PRAAx] boundedLeftInverse (joint r s β β) (joint u v β β) (G*H) (pairT g y) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [b,hh,a,e] using [subst_inst1,subst_boundedLeftInverse,quo,rem,subst_ap2]
  ipra_scope i sh Δ shifting [g,H,y]
  have x := split _ _ _ hh hi
  have l := bounded_left_inverse_at _ _ _ _ _ a x.andE₁
  have k := bounded_left_inverse_at _ _ _ _ _ e x.andE₂
  have f := joint_parts r s β β _ _ i g' _ b b hh k.andE₁
  refine .andI (lt_congr (joint_at r s β β _ _ _ _ _ b b).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul l.andE₁ k.andE₁)) ?_
  refine (joint_at u v β β _ _ _ _ _ b b).eqTrans (Prf.eqTrans ?_ (join _ _ hh))
  exact congrAdd (congrMul ((congrInst2 u f.andE₁ (.eqRefl _)).eqTrans l.andE₂) (.eqRefl _))
    ((congrInst2 v f.andE₂ (.eqRefl _)).eqTrans k.andE₂)

theorem joint_neutral (r s : PTm 2) (δ β : PTm 1) (C D H y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] neutral r C y) (e : Γ ⊢[PRAAx] neutral s D y) :
    Γ ⊢[PRAAx] neutral (joint r s δ β) (C*D) y := by
  unfold neutral
  ipra_enter [hi] with [d,b,hd,a,e] using [subst_inst1,subst_neutral]
  have x := split _ _ _ hd hi
  refine (joint_at r s δ β _ _ _ _ _ d b).eqTrans (Prf.eqTrans ?_ (join _ _ hd))
  ipra_rw [quo_zero,rem_zero] using [subst_inst2]
  exact congrAdd (congrMul (neutral_at _ _ _ _ a x.andE₁) (.eqRefl _))
    (neutral_at _ _ _ _ e x.andE₂)

#print axioms joint_range
#print axioms joint_inverse
#print axioms joint_neutral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
