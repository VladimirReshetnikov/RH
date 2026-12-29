import IPRADerivations.Foundations.FiniteKeyLookup

/-! # Membership in a finite key table

A successful membership test certifies the row returned by lookup,
including when several rows have the same key. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteKeyLookup

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB ex_cases ex_intro ex_elim one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {key : PTm 2} {N x a i : PTm n}

def contains (key : PTm 2) (N x a : PTm n) := exB (test key) N (pairT x a)

ipra_subst contains [exB,allB,subst_pairT,subst_ap1,subst_ap2]

theorem contains_cases (key : PTm 2) (N x a : PTm n) :
    Γ ⊢[PRAAx] (contains key N x a ≐ zero) ⋎ (contains key N x a ≐ one) :=
  ex_cases (test key) N (pairT x a)

theorem contains_of_hit (hi : Γ ⊢[PRAAx] lt i N) (he : Γ ⊢[PRAAx] inst2 key i x ≐ a) :
    Γ ⊢[PRAAx] contains key N x a ≐ one := by
  have e := (test_at key i x a).eqTrans (eqb_of_eq he)
  exact ex_intro (test key) (.impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))) hi

theorem contains_spec (h : Γ ⊢[PRAAx] contains key N x a ≐ one) :
    Γ ⊢[PRAAx] lt (lookup key N x a) N ⋏ inst2 key (lookup key N x a) x ≐ a := by
  have found := ex_elim (test key) (N := N) (x := pairT x a) h
  exact .andI found.andE₁ (Common.eq_of_eqb_ne
    (.impI (found.andE₂.wk.impE ((test_at key (lookup key N x a) x a).eqTrans .hyp0))))

#print axioms contains_cases
#print axioms contains_of_hit
#print axioms contains_spec

end LeanProofs.IPRA.Foundations.FiniteKeyLookup
