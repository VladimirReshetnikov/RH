import IPRADerivations.Core.BoundedSums
import IPRADerivations.Foundations.BoundedClassIndices

/-! # Classes defined by agreement on a bounded family of keys

Two indices are equivalent when all their keys agree. Both the
length of the family and the data used for each key are parameters.
A zero-length family identifies every pair of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (V : PTm 3) {M x i j k : PTm n}

private def mismatch : PTm 2 :=
  let p : PTm 2 := var 1
  let i := fstT p
  let j := fstT (sndT p)
  let x := sndT (sndT p)
  monus one (eqb (inst3 V i (var 0) x) (inst3 V j (var 0) x))

def keys : PTm 3 :=
  ap2 (sumF (mismatch V)) (fstT (var 2)) (pairT (var 0) (pairT (var 1) (sndT (var 2))))

private theorem mismatch_at (i j k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mismatch V) k (pairT i (pairT j x)) ≐
      monus one (eqb (inst3 V i k x) (inst3 V j k x)) := by
  ipra_eval! [mismatch,subst_inst3,subst_eqb]

private theorem keys_at (M i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (keys V) i j (pairT M x) ≐
      ap2 (sumF (mismatch V)) M (pairT i (pairT j x)) := by
  ipra_eval! [keys,subst_ap2]

theorem key_eq (same : Γ ⊢[PRAAx] inst3 (keys V) i j (pairT M x) ≐ zero)
    (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] inst3 V i k x ≐ inst3 V j k x := by
  have s := (keys_at V M i j x).eqSymm.eqTrans same
  exact Common.eq_of_eqb_compl_zero ((mismatch_at V i j k x).eqSymm.eqTrans
    (sum_zero_elim _ s hk))

theorem keys_of_all (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
    inst3 V (Syn.shift i) (var 0) (Syn.shift x) ≐ inst3 V (Syn.shift j) (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] inst3 (keys V) i j (pairT M x) ≐ zero := by
  refine (keys_at V M i j x).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hk] using [subst_pairT]
  exact (mismatch_at V _ _ _ _).eqTrans (Common.eqb_compl_zero_of_eq (h.allOpen.wk.impE hk))

theorem keys_laws (N M x : PTm n) :
    Γ ⊢[PRAAx] laws (keys V) N (pairT M x) := by
  unfold laws
  ipra_enter [_hi] using [subst_pairT]
  refine .andI (keys_of_all V ?_) ?_
  · exact .allI (.impI (.eqRefl _))
  · unfold row
    ipra_enter [_hj] using [subst_pairT]
    unfold common
    ipra_enter [_hk,a,b] using [subst_pairT]
    apply keys_of_all
    ipra_enter [ht] with [a,b] using [subst_inst3,subst_pairT]
    exact (key_eq V a ht).eqTrans (key_eq V b ht).eqSymm

#print axioms key_eq
#print axioms keys_of_all
#print axioms keys_laws

end LeanProofs.IPRA.Foundations.BoundedClasses
