import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFiniteTransport

/-! # Forgetting principal level

At level zero the prime test has empty range. The same transport
witness therefore works at maximal level. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem principal_none (L : PTm 2) (m D γ t u : PTm n) :
    Γ ⊢[PRAAx] principalChange L m D zero γ t u := by
  unfold principalChange
  ipra_enter [hz,hp]
  exact lt_irrefl zero _ (le_trans Common.one_le_two (le_trans hp.andE₁ hz))

theorem sends_maximal {L : PTm 2} {E a H U h D K γ t u : PTm n}
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] sends L E a H U h D zero γ t u :=
  .andI f.andE₁ (.andI f.andE₂.andE₁ (principal_none L (U*h) D γ t u))

#print axioms principal_none
#print axioms sends_maximal

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
