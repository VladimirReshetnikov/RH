import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Least representatives of a bounded equivalence relation

The test E takes two entries and a common parameter. Zero means
equivalent. The laws are required only inside the interval and only
at the chosen parameter, so the interval and the relation may vary
with the numerical inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open LeanProofs.IPRA.Search (mu search_found)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {N z i j k : PTm n}

def common (E : PTm 3) (N z i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 E (Syn.shift i) (var 0) (Syn.shift z) ≐ zero ⟶
    inst3 E (Syn.shift j) (var 0) (Syn.shift z) ≐ zero ⟶
    inst3 E (Syn.shift i) (Syn.shift j) (Syn.shift z) ≐ zero)

def row (E : PTm 3) (N z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ common E (Syn.shift N) (Syn.shift z) (Syn.shift i) (var 0))

def laws (E : PTm 3) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst3 E (var 0) (var 0) (Syn.shift z) ≐ zero ⋏
    row E (Syn.shift N) (Syn.shift z) (var 0))

ipra_subst common [Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_common]
ipra_subst laws [Syn.subst_shift,Syn.shift_subst,subst_row,subst_inst3]

theorem laws_at (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst3 E i i z ≐ zero ⋏ row E N z i := by
  ipra_elim h at i with [hi] using [laws,subst_inst3,subst_row]

theorem join (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (a : Γ ⊢[PRAAx] inst3 E i k z ≐ zero) (b : Γ ⊢[PRAAx] inst3 E j k z ≐ zero) :
    Γ ⊢[PRAAx] inst3 E i j z ≐ zero := by
  have r := (laws_at h hi).andE₂
  have c : Γ ⊢[PRAAx] common E N z i j := by
    ipra_elim r at j with [hj] using [row,subst_common]
  ipra_elim c at k with [hk,a,b] using [common,subst_inst3]

def trial (E : PTm 3) : PTm 2 := inst3 E (var 0) (fstT (var 1)) (sndT (var 1))
def least (E : PTm 3) (N z i : PTm n) := mu (trial E) N (pairT i z)

ipra_subst least [mu,subst_ap2]

theorem trial_at (E : PTm 3) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (trial E) i (pairT j z) ≐ inst3 E i j z := by
  ipra_eval [trial,subst_inst3]
  exact congrInst3 E (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

theorem least_spec (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (least E N z i) N ⋏ inst3 E (least E N z i) i z ≐ zero := by
  have e := search_found ((trial_at E i i z).eqTrans (laws_at h hi).andE₁) hi
  exact .andI e.andE₁ ((trial_at E _ _ _).eqSymm.eqTrans e.andE₂.andE₁)

theorem least_le (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] inst3 E j i z ≐ zero) :
    Γ ⊢[PRAAx] le (least E N z j) (least E N z i) := by
  have a := least_spec h hi
  have t := join h a.andE₁ hj hi a.andE₂ e
  exact (search_found ((trial_at _ _ _ _).eqTrans t) a.andE₁).andE₂.andE₂

theorem least_eq (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] inst3 E i j z ≐ zero) :
    Γ ⊢[PRAAx] least E N z i ≐ least E N z j :=
  le_antisymm (least_le h hj hi e) (least_le h hi hj (join h hj hi hj (laws_at h hj).andE₁ e))

theorem least_fixed (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] least E N z (least E N z i) ≐ least E N z i :=
  least_eq h (least_spec h hi).andE₁ hi (least_spec h hi).andE₂

#print axioms join
#print axioms least_spec
#print axioms least_eq
#print axioms least_fixed

end LeanProofs.IPRA.Foundations.BoundedClasses
