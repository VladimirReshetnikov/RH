import IPRADerivations.Foundations.BoundedReflection

/-! # Inverting a finite key table on its image

A repeated key needs only one representative. The bounded search
returns an in-range row whenever the key occurs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteKeyLookup

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit ex_intro ex_elim one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (key : PTm 2) : PTm 2 :=
  eqb (inst2 key (var 0) (fstT (var 1))) (sndT (var 1))

def lookup (key : PTm 2) (N x a : PTm n) := wit (test key) N (pairT x a)

ipra_subst lookup [wit,Search.mu]

theorem test_at (key : PTm 2) (i x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (test key) i (pairT x a) ≐ eqb (inst2 key i x) a := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x a] (test key) ≐ _
  simp only [test,subst_eqb,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact Common.congrEqb (congrInst2 key (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem hit {key : PTm 2} {N x a i : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (he : Γ ⊢[PRAAx] inst2 key i x ≐ a) :
    Γ ⊢[PRAAx] lt (lookup key N x a) N ⋏ inst2 key (lookup key N x a) x ≐ a := by
  have at_i := (test_at key i x a).eqTrans (eqb_of_eq he)
  have found := ex_elim (test key) (ex_intro (test key)
    (.impI (one_ne_zero _ (at_i.wk.eqSymm.eqTrans .hyp0))) hi)
  refine .andI found.andE₁ (.orE (eq_or_ne (inst2 key (lookup key N x a) x) a) .hyp0 ?_)
  exact .botE _ (found.andE₂.wk.impE ((test_at _ _ _ _).eqTrans (eqb_of_ne .hyp0)))

#print axioms hit

end LeanProofs.IPRA.Foundations.FiniteKeyLookup
