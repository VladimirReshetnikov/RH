import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceSparse
import IPRADerivations.Core.LinearCombination

/-! Transfer row flags to a single marked set. Only the two indicator
identities are needed, even when the envelope has repeated entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sparse_transfer {M H X R Y : PTm n} (h : PTm n)
    (own : Γ ⊢[PRAAx] marked M * marked X ≐ marked M * marked Y)
    (other : Γ ⊢[PRAAx] marked H * marked X + marked R ≐ marked H * marked Y) :
    Γ ⊢[PRAAx] sparseCharge M H X R h ≐ neighborCharge M H Y h := by
  have x : Γ ⊢[PRAAx] one ≐ eqb X zero + marked X := eq_add_of_le (Common.eqb_le_one _ _)
  have y : Γ ⊢[PRAAx] one ≐ eqb Y zero + marked Y := eq_add_of_le (Common.eqb_le_one _ _)
  unfold sparseCharge neighborCharge neighborTerm
  ipra_lc 𝔞 (marked M * eqb h one) * natEq y - 𝔞 (marked M * eqb h one) * natEq x -
    𝔞 (eqb h one) * natEq own + natEq other

#print axioms sparse_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
