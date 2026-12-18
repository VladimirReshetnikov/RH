import IPRADerivations.Foundations.BoundedClasses

/-! # Number the classes by increasing least representative

The fixed points of the least representative map can be listed
by filtered enumeration. Each input has a class number, and reading
the list at that number recovers its least representative. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open BoundedEnumeration (vb listed)
open FilteredEnumeration (rank sel)
open FilteredEnumerationCode (sel_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {N z i j : PTm n}

def test (E : PTm 3) : PTm 2 :=
  monus one (eqb (least E (fstT (var 1)) (sndT (var 1)) (var 0)) (var 0))

def size (E : PTm 3) (N z : PTm n) := rank (vb (test E)) N (pairT N z)
def rep (E : PTm 3) (N z j : PTm n) := sel (vb (test E)) j N (pairT N z)
def index (E : PTm 3) (N z i : PTm n) := rank (vb (test E)) (least E N z i) (pairT N z)

ipra_subst size [rank,subst_ap2]
ipra_subst rep [sel,BoundedReflection.wit,Search.mu,subst_ap2]
ipra_subst index [rank,subst_ap2,subst_least]

theorem test_at (E : PTm 3) (N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (test E) i (pairT N z) ≐ monus one (eqb (least E N z i) i) := by
  ipra_eval [test,subst_least,subst_eqb]

theorem index_spec (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rep E N z (index E N z i) ≐ least E N z i ⋏ lt (index E N z i) (size E N z) :=
  listed (least_spec h hi).andE₁
    ((test_at _ _ _ _).eqTrans (Common.eqb_compl_zero_of_eq (least_fixed h hi)))

theorem index_eq (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] inst3 E i j z ≐ zero) :
    Γ ⊢[PRAAx] index E N z i ≐ index E N z j :=
  congrAp2 _ (least_eq h hi hj e) (.eqRefl _)

theorem rep_spec (hj : Γ ⊢[PRAAx] lt j (size E N z)) :
    Γ ⊢[PRAAx] lt (rep E N z j) N ⋏ index E N z (rep E N z j) ≐ j := by
  have r := BoundedEnumeration.entry (f := test E) hj
  have e := Common.eq_of_eqb_compl_zero ((test_at _ _ _ _).eqSymm.eqTrans r.andE₂.andE₁)
  exact .andI r.andE₁ ((congrAp2 _ e (.eqRefl _)).eqTrans r.andE₂.andE₂)

theorem related_rep (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst3 E i (rep E N z (index E N z i)) z ≐ zero := by
  have l := least_spec h hi
  exact (congrInst3 _ (.eqRefl _) (index_spec h hi).andE₁ (.eqRefl _)).eqTrans
    (join h hi l.andE₁ hi (laws_at h hi).andE₁ l.andE₂)

theorem related_of_index (h : Γ ⊢[PRAAx] laws E N z) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] index E N z i ≐ index E N z j) :
    Γ ⊢[PRAAx] inst3 E i j z ≐ zero := by
  have r := rep_spec (index_spec h hj).andE₂
  have same := sel_congr (vb (test E)) e (.eqRefl N) (.eqRefl (pairT N z))
  exact join h hi hj r.andE₁
    ((congrInst3 _ (.eqRefl _) same.eqSymm (.eqRefl _)).eqTrans (related_rep h hi))
    (related_rep h hj)

#print axioms index_spec
#print axioms index_eq
#print axioms rep_spec
#print axioms related_of_index

end LeanProofs.IPRA.Foundations.BoundedClasses
