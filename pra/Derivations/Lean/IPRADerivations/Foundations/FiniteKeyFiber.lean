import IPRADerivations.Foundations.FiniteKeyLookup
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # The first match depends only on the matching indices

The two keys and their values can be unrelated. Membership in a
single fiber suffices to determine whether the search for an input
row returns a particular index. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Foundations.FiniteKeyLookup

open_ipra
open BoundedReflection (ex_least one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F G : PTm 2} {N i j x y a b : PTm n}

theorem least (N : PTm n) (eq : Γ ⊢[PRAAx] inst2 F i x ≐ a) :
    Γ ⊢[PRAAx] le (lookup F N x a) i := by
  refine .orE (lt_or_le i (lookup F N x a)) ?_ Prf.hyp0
  have pass := (test_at F i x a).eqTrans (eqb_of_eq eq)
  exact .botE _ (one_ne_zero _ (pass.wk.eqSymm.eqTrans (ex_least (test F) Prf.hyp0)))

def contained (F G : PTm 2) (N x y a b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 F (var 0) (Syn.shift x) ≐ Syn.shift a ⟶
    inst2 G (var 0) (Syn.shift y) ≐ Syn.shift b)

ipra_subst contained [Syn.subst_shift,Syn.shift_subst]

theorem transfer (h : Γ ⊢[PRAAx] contained F G N x y a b) (hi : Γ ⊢[PRAAx] lt i N)
    (match₁ : Γ ⊢[PRAAx] inst2 F i x ≐ a) : Γ ⊢[PRAAx] inst2 G i y ≐ b := by
  ipra_elim h at i with [hi,match₁] using [contained,subst_inst2]

theorem lookup_equal (fg : Γ ⊢[PRAAx] contained F G N x y a b)
    (gf : Γ ⊢[PRAAx] contained G F N y x b a) (hi : Γ ⊢[PRAAx] lt i N)
    (eq : Γ ⊢[PRAAx] inst2 F i x ≐ a) :
    Γ ⊢[PRAAx] lookup F N x a ≐ lookup G N y b := by
  have f := hit hi eq
  have g := hit hi (transfer fg hi eq)
  exact le_antisymm (least N (transfer gf g.andE₁ g.andE₂)) (least N (transfer fg f.andE₁ f.andE₂))

def sameFiber (F G : PTm 2) (N j x y : PTm n) :=
  contained F G N x y (inst2 F j x) (inst2 G j y) ⋏
  contained G F N y x (inst2 G j y) (inst2 F j x)

ipra_subst sameFiber [subst_contained,subst_inst2]

theorem transfer_match (h : Γ ⊢[PRAAx] sameFiber F G N j x y) (hi : Γ ⊢[PRAAx] lt i N)
    (dest : Γ ⊢[PRAAx] lookup F N x (inst2 F i x) ≐ j) :
    Γ ⊢[PRAAx] lookup G N y (inst2 G i y) ≐ j := by
  have f := hit hi (.eqRefl (inst2 F i x))
  have eq := f.andE₂.eqSymm.eqTrans (congrInst2 F dest (.eqRefl _))
  have v := transfer h.andE₁ hi eq
  have same := lookup_equal h.andE₁ h.andE₂ hi eq
  ipra_rw [eq] at dest using [subst_lookup]
  ipra_rw [v] using [subst_lookup]
  exact same.eqSymm.eqTrans dest

#print axioms least
#print axioms lookup_equal
#print axioms transfer_match

end LeanProofs.IPRA.Foundations.FiniteKeyLookup
