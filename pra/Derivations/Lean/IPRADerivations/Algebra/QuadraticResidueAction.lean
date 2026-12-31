import IPRADerivations.Algebra.QuadraticResiduePacking
import IPRADerivations.Foundations.BoundedInverse

/-! # Matrix action on packed residue columns

A column over the quadratic order modulo K has two base-K digits per
coordinate. Left multiplication by a square matrix acts on this finite
interval, and packing commutes with the action. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedRange boundedInto)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_rect_mod_right (A B C : QBody) (a b : ZT n) (K M N L x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (e : Γ ⊢[PRAAx] rectMod B C K N L y z) :
    Γ ⊢[PRAAx] rectMod (A.mul B) (A.mul C) K M L (mulArgs a b N x y) (mulArgs a b N x z) := by
  unfold rectMod
  ipra_enter [_hi,hj] with [hk,e] using [subst_rectMod,mulArgs,subst_args,subst_pairT]
  refine congr_trans (congr_of_eq hk (mul_at A B _ _ _ _ _ _ _))
    (congr_trans (product_mod_right A B C _ _ _ _ _ _ _ _ _ _ hk ?_)
      (congr_symm (congr_of_eq hk (mul_at A C _ _ _ _ _ _ _))))
  ipra_enter [ht] with [e,hj] using [subst_rectMod]
  exact rect_mod_at B C _ _ _ _ _ _ _ e ht hj

def columnLimit (K N : PTm n) := pw K (N*one+N*one)

def residueActionArgs (a b : ZT n) (K N x : PTm n) := args a b (pairT K (pairT N x))

ipra_subst columnLimit [pw,subst_ap2]
ipra_subst residueActionArgs [subst_args,subst_pairT]

private def actionBody (A : QBody) : PTm 8 :=
  packResidues (A.mul residueMatrix) (var 5) (var 6) one
    (mulArgs ⟨var 1,var 2⟩ ⟨var 3,var 4⟩ (var 6) (var 7) (residueArgs (var 5) one (var 0)))

def residueAction (A : QBody) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) (actionBody A)

theorem residue_action_at (A : QBody) (a b : ZT n) (K N x w : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueAction A) w (residueActionArgs a b K N x) ≐
      packResidues (A.mul residueMatrix) K N one (mulArgs a b N x (residueArgs K one w)) := by
  refine (subst_pairVector_eq (Γ := Γ) (k := 6) (actionBody A) w ![a.pos,a.neg,b.pos,b.neg,K,N,x]).eqTrans ?_
  simp only [actionBody,subst_packResidues,mulArgs,subst_args,subst_pairT,subst_residueArgs,
    one,PTm.subst_succ,PTm.subst_zero]
  exact .eqRefl _

theorem residue_action_range (A : QBody) (a b : ZT n) (K N x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] boundedRange (residueAction A) (columnLimit K N) (residueActionArgs a b K N x) := by
  unfold boundedRange boundedInto
  ipra_enter [_hw] with [hk] using [subst_columnLimit,subst_residueActionArgs]
  exact lt_congr (residue_action_at A _ _ _ _ _ _).eqSymm (.eqRefl _)
    (pack_residues _ _ _ _ _ hk).andE₁

theorem residue_action_pack (A V : QBody) (a b : ZT n) (K N x z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] inst2 (residueAction A) (packResidues V K N one z) (residueActionArgs a b K N x) ≐
      packResidues (A.mul V) K N one (mulArgs a b N x z) := by
  refine (residue_action_at A a b K N x _).eqTrans (pack_residues_eq _ _ _ _ _ _ _ hk ?_)
  exact mul_rect_mod_right A residueMatrix V a b K N N one x _ z hk
    (rect_mod_symm _ _ _ _ _ _ _ (pack_residues V K N one z hk).andE₂)

#print axioms mul_rect_mod_right
#print axioms subst_columnLimit
#print axioms subst_residueActionArgs
#print axioms residue_action_at
#print axioms residue_action_range
#print axioms residue_action_pack

end LeanProofs.IPRA.QBody
