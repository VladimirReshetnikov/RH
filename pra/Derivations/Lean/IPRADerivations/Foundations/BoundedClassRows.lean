import IPRADerivations.Foundations.BoundedClassIndices

/-! # Coordinates within classes of a common size

The listing A and the decoder D may use any point of a class as
origin. Fixing the least representative makes both coordinates
canonical. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open FilteredEnumerationCode (sel_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E A D : PTm 3} {N z h a i j r : PTm n}

def outward (E A D : PTm 3) (N h z r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    let i := inst3 A (var 0) (Syn.shift r) (Syn.shift z)
    lt i (Syn.shift N) ⋏ inst3 E i (Syn.shift r) (Syn.shift z) ≐ zero ⋏
      inst3 D i (Syn.shift r) (Syn.shift z) ≐ var 0)

def inward (E A D : PTm 3) (N h z r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst3 E (var 0) (Syn.shift r) (Syn.shift z) ≐ zero ⟶
    let a := inst3 D (var 0) (Syn.shift r) (Syn.shift z)
    lt a (Syn.shift h) ⋏ inst3 A a (Syn.shift r) (Syn.shift z) ≐ var 0)

def uniform (E A D : PTm 3) (N h z : PTm n) :=
  laws E N z ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    outward E A D (Syn.shift N) (Syn.shift h) (Syn.shift z) (var 0) ⋏
    inward E A D (Syn.shift N) (Syn.shift h) (Syn.shift z) (var 0))

ipra_subst outward [Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst inward [Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst uniform [Syn.subst_shift,Syn.shift_subst,subst_laws,subst_outward,subst_inward]

theorem uniform_at (u : Γ ⊢[PRAAx] uniform E A D N h z) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] outward E A D N h z r ⋏ inward E A D N h z r := by
  ipra_elim u.andE₂ at r with [hr] using [subst_outward,subst_inward]

def point (E A : PTm 3) (N z a j : PTm n) := inst3 A a (rep E N z j) z
def offset (E D : PTm 3) (N z i : PTm n) := inst3 D i (rep E N z (index E N z i)) z

ipra_subst point [subst_inst3,subst_rep]
ipra_subst offset [subst_inst3,subst_rep,subst_index]

theorem point_spec (u : Γ ⊢[PRAAx] uniform E A D N h z)
    (ha : Γ ⊢[PRAAx] lt a h) (hj : Γ ⊢[PRAAx] lt j (size E N z)) :
    let i := point E A N z a j
    Γ ⊢[PRAAx] lt i N ⋏ index E N z i ≐ j ⋏ offset E D N z i ≐ a := by
  intro i
  have rr := rep_spec hj
  have g := (uniform_at u rr.andE₁).andE₁
  have p : Γ ⊢[PRAAx] lt i N ⋏ inst3 E i (rep E N z j) z ≐ zero ⋏ inst3 D i (rep E N z j) z ≐ a := by
    ipra_elim g at a with [ha] using [outward,subst_inst3,i,point]
  have id := (index_eq u.andE₁ p.andE₁ rr.andE₁ p.andE₂.andE₁).eqTrans rr.andE₂
  have e := sel_congr (BoundedEnumeration.vb (test E)) id (.eqRefl N) (.eqRefl (pairT N z))
  exact .andI p.andE₁ (.andI id
    ((congrInst3 D (.eqRefl _) e (.eqRefl _)).eqTrans p.andE₂.andE₂))

theorem offset_spec (u : Γ ⊢[PRAAx] uniform E A D N h z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (offset E D N z i) h ⋏ point E A N z (offset E D N z i) (index E N z i) ≐ i := by
  have b := (index_spec u.andE₁ hi).andE₂
  have g := (uniform_at u (rep_spec b).andE₁).andE₂
  ipra_elim g at i with [hi,related_rep u.andE₁ hi] using [inward,subst_inst3,offset,point]

#print axioms point_spec
#print axioms offset_spec

end LeanProofs.IPRA.Foundations.BoundedClasses
