import IPRADerivations.Foundations.BoundedClassLabels

/-! # A bounded set of pairs with a full projection

When at most M different pairs occur, examples over every second
coordinate below M determine the first coordinate everywhere. The
domain may list the same pair many times. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open BoundedInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j M N z : PTm n} {B L F : PTm 2}

def joint (B L : PTm 2) : PTm 3 :=
  monus one (eqb (inst2 B (var 0) (var 2)) (inst2 B (var 1) (var 2))) +
  monus one (eqb (inst2 L (var 0) (var 2)) (inst2 L (var 1) (var 2)))

private theorem at_joint (B L : PTm 2) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst3 (joint B L) i j z ≐
      monus one (eqb (inst2 B i z) (inst2 B j z)) +
      monus one (eqb (inst2 L i z) (inst2 L j z)) := by
  ipra_eval! [joint,subst_eqb,subst_inst2]

theorem joint_of_eq (a : Γ ⊢[PRAAx] inst2 B i z ≐ inst2 B j z)
    (b : Γ ⊢[PRAAx] inst2 L i z ≐ inst2 L j z) :
    Γ ⊢[PRAAx] inst3 (joint B L) i j z ≐ zero :=
  (at_joint B L i j z).eqTrans ((congrAdd (Common.eqb_compl_zero_of_eq a)
    (Common.eqb_compl_zero_of_eq b)).eqTrans (add_zero zero))

theorem joint_eq (h : Γ ⊢[PRAAx] inst3 (joint B L) i j z ≐ zero) :
    Γ ⊢[PRAAx] inst2 B i z ≐ inst2 B j z ⋏ inst2 L i z ≐ inst2 L j z := by
  have a := (at_joint B L i j z).eqSymm.eqTrans h
  exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left a))
    (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right a))

theorem joint_laws (B L : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] laws (joint B L) N z := by
  unfold laws
  ipra_enter [_hi]
  refine .andI (joint_of_eq (.eqRefl _) (.eqRefl _)) ?_
  unfold row common
  ipra_enter [_hj,_hk,a,b]
  have s := joint_eq a
  have t := joint_eq b
  exact joint_of_eq (s.andE₁.eqTrans t.andE₁.eqSymm) (s.andE₂.eqTrans t.andE₂.eqSymm)

theorem joint_stable (B L : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] stable (joint B L) L N z := by
  unfold stable
  ipra_enter [hi]
  exact (joint_eq (related_rep (joint_laws B L _ _) hi)).andE₂.eqSymm

theorem pair_determined (cap : Γ ⊢[PRAAx] le (size (joint B L) N z) M)
    (into : Γ ⊢[PRAAx] boundedInto F M N z) (back : Γ ⊢[PRAAx] boundedLeftInv F L M z z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 L i z) M ⋏ inst2 B i z ≐ inst2 B (inst2 F (inst2 L i z) z) z := by
  have h := class_of_label (joint_laws B L _ _) cap (joint_stable B L _ _) into back hi
  exact .andI h.andE₁ (joint_eq h.andE₂).andE₁

#print axioms joint_of_eq
#print axioms joint_eq
#print axioms joint_laws
#print axioms joint_stable
#print axioms pair_determined

end LeanProofs.IPRA.Foundations.BoundedClasses
