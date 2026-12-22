import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Header

/-! # Iterated truncated subtraction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.IteratedMonus

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monus_monus_add (X k j : PTm n) : Γ ⊢[PRAAx] monus (monus X k) j ≐ monus X (k + j) := by
  ipra_qfind_at j with
    (monus (monus (Syn.shift X) (Syn.shift k)) (var 0) ≐ monus (Syn.shift X) (Syn.shift k + var 0))
  · exact (monus_zero _).eqTrans (congrMonus (.eqRefl _) (add_zero _)).eqSymm
  · refine (monus_succ _ _).eqTrans ((congrPred Prf.hyp0).eqTrans ?_)
    exact (monus_succ _ _).eqSymm.eqTrans (congrMonus (.eqRefl _) (add_succ _ _).eqSymm)

#print axioms monus_monus_add

end LeanProofs.IPRA.Foundations.IteratedMonus
