import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic

/-! # Dyadic logarithm bounds on positive integer codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_dyadic {P W : PTm n} {b : ZT n} (hP : Γ ⊢[PRAAx] le one P)
    (bound : Γ ⊢[PRAAx] le P (pw two W)) (h : Γ ⊢[PRAAx] zle (ZT.ofNat W) b) :
    Γ ⊢[PRAAx] under P one one b := by
  have log : Γ ⊢[PRAAx] under P one one (ZT.ofNat W * ZT.ofNat one) :=
    .andI (.andI hP (le_refl one)) (log_le_of_le_two_pow P W hP bound)
  exact under_weaken (le_refl one) log (by ipra_zle zsl h)

#print axioms under_dyadic

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
