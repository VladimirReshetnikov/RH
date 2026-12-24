import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.BoundedLabelLookup
import IPRADerivations.Foundations.BoundedLabelImage
import IPRADerivations.Foundations.DivisionBounds

/-! # A total lookup into the finite image of two programs

Reducing the index modulo the positive image size makes the result
valid even for absent pairs. For a represented pair the reduction is
the identity. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {N i j y l : PTm n}

def pairNumber (F G : PTm 2) (N i j y : PTm n) :=
  rem (index (joint F G) N y (findPair F G N i j y)) (size (joint F G) N y)

ipra_subst pairNumber [rem,subst_ap2,subst_index,subst_findPair,subst_size]

theorem pairNumber_lt (F G : PTm 2) (i j y : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (pairNumber F G N i j y) (size (joint F G) N y) :=
  DivisionBounds.rem_lt _ _ (joint_size_pos F G y hn)

theorem pairNumber_eq (hl : Γ ⊢[PRAAx] lt l N)
    (hf : Γ ⊢[PRAAx] inst2 F l y ≐ i) (hg : Γ ⊢[PRAAx] inst2 G l y ≐ j) :
    Γ ⊢[PRAAx] pairNumber F G N i j y ≐ index (joint F G) N y l := by
  ipra_rcases findPair_hit hl hf hg as ⟨hk,a,b⟩
  have eq := (joint_index_iff F G y hk hl).iffMpr
    (.andI (a.eqTrans hf.eqSymm) (b.eqTrans hg.eqSymm))
  have hi := (index_spec (joint_laws F G N y) hk).andE₂
  exact (Division.div_mod_of_lt (Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) hi)) hi).andE₂.eqTrans eq

#print axioms subst_pairNumber

#print axioms pairNumber_lt
#print axioms pairNumber_eq

end LeanProofs.IPRA.Foundations.BoundedClasses
