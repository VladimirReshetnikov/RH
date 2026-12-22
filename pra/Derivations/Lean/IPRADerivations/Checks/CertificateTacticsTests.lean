import IPRADerivations.Core.CertificateTactics

/-! # Integer order certificates with and without a simp list or a linear combination -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.CertificateTacticsTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v : ZT n}

example : Γ ⊢[PRAAx] zle (ZT.ofNat two) (ZT.natLit 2) := by
  ipra_zle [two] 0

private def twice (x : ZT n) := x + x

example (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle u v ⋏ zle (twice u) (twice v) := by
  refine .andI ?_ ?_
  · ipra_zle zsl h
  · fail_if_success ipra_zle [twice] zsl h
    ipra_zle [twice] 2 * zsl h

example (h : Γ ⊢[PRAAx] ZT.eq u v) : Γ ⊢[PRAAx] zle u v ⋏ zle (twice u) (twice v) := by
  refine .andI ?_ ?_
  · ipra_zle 0 with -ZT.toZ_eq h
  · ipra_zle [twice] 0 with -2 * ZT.toZ_eq h

example (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle (twice u) (twice v) := by
  ipra_zle2 [twice] 4 * zsl h

end LeanProofs.IPRA.Checks.CertificateTacticsTests
