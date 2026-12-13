import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionJointInverse

/-! Right translation followed by the divided label agrees with the requested translation for the product action. Pack both the moved class and the divided label and check their high and low digits independently. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem composition {r : PTm 2} {C g h u y i : PTm n}
    (a : Γ ⊢[PRAAx] composes r C g h u y) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] inst2 r i (pairT h y) ≐ inst2 r (inst2 r i (pairT g y)) (pairT u y) := by
  ipra_elim a at i with [hi] using [composes]

theorem joint_composes (r s p q v : PTm 2) (δ β : PTm 1) (C D H g h y : PTm n)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) (b : Γ ⊢[PRAAx] inst1 β y ≐ H)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (c : Γ ⊢[PRAAx] boundedRange s D (pairT (rem g H) y))
    (k : Γ ⊢[PRAAx] boundedLeftInverse q v H (pairT (rem g H) y))
    (a : Γ ⊢[PRAAx] composes r C (quo g H) (quo h H)
      (inst2 p (quo h H) (pairT (quo g H) y)) y)
    (e : Γ ⊢[PRAAx] composes s D (rem g H) (rem h H)
      (inst2 q (rem h H) (pairT (rem g H) y)) y) :
    Γ ⊢[PRAAx] composes (joint r s δ β) (C*D) g h (inst2 (joint p q β β) h (pairT g y)) y := by
  unfold composes
  ipra_enter [hi] with [a,e,d,b,hd,hh,c,k] using [subst_composes,subst_inst1,
    subst_boundedRange,subst_boundedLeftInverse,quo,rem,subst_ap2]
  ipra_scope i sh Δ shifting [g,h,H,D,y]
  have x := split _ _ _ hd hi
  have z := joint_parts r s δ β _ _ i g' _ d b hd (range_at _ _ _ _ c x.andE₂)
  have w := joint_parts p q β β _ _ h' g' _ b b hh
    (bounded_left_inverse_at _ _ _ _ _ k (div_mod_at (Common.pos_of_one_le hh)).andE₂).andE₁
  have l := congrInst2 r z.andE₁ (Common.congrPairT w.andE₁ (Prf.eqRefl y'))
  have m := congrInst2 s z.andE₂ (Common.congrPairT w.andE₂ (Prf.eqRefl y'))
  refine (joint_at r s δ β _ _ i h' _ d b).eqTrans (Prf.eqTrans ?_
    (joint_at r s δ β _ _ _ _ _ d b).eqSymm)
  exact congrAdd (congrMul ((composition a x.andE₁).eqTrans l.eqSymm) (.eqRefl _))
    ((composition e x.andE₂).eqTrans m.eqSymm)

#print axioms joint_composes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
