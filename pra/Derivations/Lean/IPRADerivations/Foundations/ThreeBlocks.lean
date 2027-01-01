import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-! # A common row program on three consecutive blocks

The first two block sizes are a and b. An index j selects a program
without changing its row i or its parameter x. Either block can be
empty. The third program covers all indices from a+b onwards. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.Foundations.ThreeBlocks

open_ipra
open BoundedSyntax (ltBit subst_ltBit lt_bit_zero_of_le lt_bit_one_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b j : PTm n}

def data (a b x : PTm n) := pairT (pairT a b) x

private def select (j a u v : PTm n) :=
  ltBit j a*u + monus one (ltBit j a)*v

ipra_subst data
ipra_subst select

private theorem before (u v : PTm n) (h : Γ ⊢[PRAAx] lt j a) :
    Γ ⊢[PRAAx] select j a u v ≐ u := by
  unfold select
  ipra_rw* [(lt_bit_one_iff j a).iffMpr h,monus_self,one_mul,zero_mul,add_zero]

private theorem after (u v : PTm n) (h : Γ ⊢[PRAAx] le a j) :
    Γ ⊢[PRAAx] select j a u v ≐ v := by
  unfold select
  ipra_rw* [lt_bit_zero_of_le h,monus_zero,one_mul,zero_mul,zero_add]

def body (f g h : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let p := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  select j (fstT p) (inst2 f (var 0) x)
    (select j (fstT p + sndT p) (inst2 g (var 0) x) (inst2 h (var 0) x))

variable (f g h : PTm 2)

private theorem read (i j a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f g h) i (pairT j (data a b x)) ≐
      select j a (inst2 f i x) (select j (a+b) (inst2 g i x) (inst2 h i x)) := by
  unfold data
  ipra_eval! [body,subst_select,subst_inst2]

theorem first (i b x : PTm n) (lo : Γ ⊢[PRAAx] lt j a) :
    Γ ⊢[PRAAx] inst2 (body f g h) i (pairT j (data a b x)) ≐ inst2 f i x :=
  (read f g h _ _ _ _ _).eqTrans (before _ _ lo)

theorem middle (i x : PTm n) (lo : Γ ⊢[PRAAx] le a j) (hi : Γ ⊢[PRAAx] lt j (a+b)) :
    Γ ⊢[PRAAx] inst2 (body f g h) i (pairT j (data a b x)) ≐ inst2 g i x :=
  (read f g h _ _ _ _ _).eqTrans ((after _ _ lo).eqTrans (before _ _ hi))

theorem last (i x : PTm n) (lo : Γ ⊢[PRAAx] le (a+b) j) :
    Γ ⊢[PRAAx] inst2 (body f g h) i (pairT j (data a b x)) ≐ inst2 h i x :=
  (read f g h _ _ _ _ _).eqTrans
    ((after _ _ (le_trans (le_add_right _ _) lo)).eqTrans (after _ _ lo))

#print axioms subst_data
#print axioms before
#print axioms after
#print axioms read
#print axioms first
#print axioms middle
#print axioms last

end LeanProofs.IPRA.Foundations.ThreeBlocks
