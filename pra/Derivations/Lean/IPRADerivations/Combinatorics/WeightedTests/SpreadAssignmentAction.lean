import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentCosets

/-! # From slotwise action laws to all partial assignments

Only positive digits represent actual labels. The default value at
a vacant slot is zero for every translate, so no action law at
digit zero is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def law (p V : PTm 2) (L u z g h j d : PTm n) :=
  let w := pairT j (pairT d z)
  lt (inst2 V g w) L ⋏
    (eqb (inst2 V h w) (inst2 V g w) ≐ eqb (inst2 V (inst2 p h (pairT g u)) w) (inst2 V zero w))

def lawsSlot (p V : PTm 2) (q L u z g h j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ le one (var 0) ⟶ law p V (Syn.shift L)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (Syn.shift j) (var 0))

def lawsPair (p V : PTm 2) (q f L u z g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ lawsSlot p V (Syn.shift q) (Syn.shift L)
    (Syn.shift u) (Syn.shift z) (Syn.shift g) (Syn.shift h) (var 0))

def lawsRow (p V : PTm 2) (G q f L u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ lawsPair p V (Syn.shift q) (Syn.shift f)
    (Syn.shift L) (Syn.shift u) (Syn.shift z) (Syn.shift g) (var 0))

def laws (p V : PTm 2) (G q f L u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ lawsRow p V (Syn.shift G) (Syn.shift q)
    (Syn.shift f) (Syn.shift L) (Syn.shift u) (Syn.shift z) (var 0))

ipra_subst law
ipra_subst lawsSlot [Syn.subst_shift,Syn.shift_subst]
ipra_subst lawsPair [Syn.subst_shift,Syn.shift_subst]
ipra_subst lawsRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst laws [Syn.subst_shift,Syn.shift_subst]

variable {p V : PTm 2} {G q f L u z g h j d : PTm n}

theorem laws_at (a : Γ ⊢[PRAAx] laws p V G q f L u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hd : Γ ⊢[PRAAx] lt d q) (pos : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] law p V L u z g h j d := by
  have row : Γ ⊢[PRAAx] lawsRow p V G q f L u z g := by
    ipra_elim a at g with [hg] using [laws,subst_lawsRow]
  have pair : Γ ⊢[PRAAx] lawsPair p V q f L u z g h := by
    ipra_elim row at h with [hh] using [lawsRow,subst_lawsPair]
  have slot : Γ ⊢[PRAAx] lawsSlot p V q L u z g h j := by
    ipra_elim pair at j with [hj] using [lawsPair,subst_lawsSlot]
  ipra_elim slot at d with [hd,pos] using [lawsSlot,subst_law]

theorem action_live (V : PTm 2) (s j z : PTm n) (pos : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] action V s j d z ≐ inst2 V s (pairT j (pairT d z)) :=
  (congrMul (Common.sg_of_one_le pos) (.eqRefl _)).eqTrans (one_mul _)

theorem action_vacant (V : PTm 2) (s j z : PTm n) (vac : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] action V s j d z ≐ zero := by
  unfold action
  ipra_rw [vac,sg_zero,zero_mul] using [sg,subst_inst2]

theorem equivariant_at_of_laws (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (a : Γ ⊢[PRAAx] laws p V G q f L u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] equivariantAt p V q L u x z g h j := by
  have hd : Γ ⊢[PRAAx] lt (digit q x j) q := (div_mod_at (Common.pos_of_one_le hq)).andE₂
  unfold equivariantAt entry
  ipra_rcases lt_or_le zero (digit q x j) as pos | empty with [a,hg,hh,hj,hd,hL]
  · ipra_rw [action_live V g j z pos,action_live V h j z pos,
      action_live V (inst2 p h (pairT g u)) j z pos,action_live V zero j z pos]
      using [subst_action,subst_digit]
    exact laws_at a hg hh hj hd pos
  · have vac := le_antisymm empty (zero_le _)
    ipra_rw [action_vacant V g j z vac,action_vacant V h j z vac,
      action_vacant V (inst2 p h (pairT g u)) j z vac,action_vacant V zero j z vac]
      using [subst_action,subst_digit]
    exact .andI hL (.eqRefl _)

theorem equivariant_of_laws (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (a : Γ ⊢[PRAAx] laws p V G q f L u z) :
    Γ ⊢[PRAAx] equivariant p V G q f L u x z := by
  unfold equivariant equivariantRow equivariantPair
  ipra_enter [hg,hh,hj] with [hq,hL,a] using [subst_laws,subst_equivariantAt]
  exact equivariant_at_of_laws _ hq hL a hg hh hj

#print axioms laws_at
#print axioms equivariant_of_laws

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
