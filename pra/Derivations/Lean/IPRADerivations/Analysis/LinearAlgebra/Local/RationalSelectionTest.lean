import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedSelection

/-! # The finite test for a balanced representative

A trial can disqualify the input only when its output is balanced.
The test itself is defined on all columns, including zero. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex (lex subst_lex)
open RationalColumnComparison (reader)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

def passes (E e d D C X k : PTm n) :=
  let Y := trial E e d D C X k
  balanced E d C Y ⟶ lex reader X Y d

def selected (E e d D C X : PTm n) :=
  balanced E d C X ⋏ Fm.all (lt (var 0) (Syn.shift (trials d D C)) ⟶
    passes (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift D) (Syn.shift C)
      (Syn.shift X) (var 0))

ipra_subst passes [subst_balanced,subst_trial,subst_lex]
ipra_subst selected [subst_balanced,subst_trials,subst_passes]

theorem selected_passes (h : Γ ⊢[PRAAx] selected E e d D C X)
    (hk : Γ ⊢[PRAAx] lt k (trials d D C)) :
    Γ ⊢[PRAAx] passes E e d D C X k := by
  ipra_elim h.andE₂ at k with [hk] using [subst_passes]

theorem selected_at (h : Γ ⊢[PRAAx] selected E e d D C X)
    (hk : Γ ⊢[PRAAx] lt k (trials d D C))
    (b : Γ ⊢[PRAAx] balanced E d C (trial E e d D C X k)) :
    Γ ⊢[PRAAx] lex reader X (trial E e d D C X k) d :=
  (selected_passes h hk).impE b

#print axioms subst_selected
#print axioms selected_passes
#print axioms selected_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
