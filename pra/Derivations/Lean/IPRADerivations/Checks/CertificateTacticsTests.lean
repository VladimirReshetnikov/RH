import IPRADerivations.Core.CertificateTactics

/-! # Integer order certificates with and without a simp list or a linear combination -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.CertificateTacticsTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v : ZT n}

example : Γ ⊢[PRAAx] zle (ZT.ofNat two) (ZT.natLit 2) := by
  ipra_zle [two] 0

example (a b : PTm n) : Γ ⊢[PRAAx] zle ⟨a, b⟩ (ZT.ofNat a) := by
  ipra_zle (𝔞 b)

example (a b : PTm n) : ZT.toZ Γ (u + (⟨a, b⟩ : ZT n)) = ZT.toZ Γ u + (𝔞 a - 𝔞 b) := by
  zsimp

example {k : ℕ} (f : Fin k → ZT n) (a b : PTm n) :
    ZT.toZ Γ ⟨a, b⟩ + ZT.toZ Γ (ZT.sumFin f) = (𝔞 a - 𝔞 b) + ∑ i, ZT.toZ Γ (f i) := by
  fail_if_success simp only [ipra_defs]
  ipra_norm

private def twice (x : ZT n) := x + x

example (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    ZT.toZ Γ (twice u) + sl h = (ZT.toZ Γ u + ZT.toZ Γ u) + (𝔞 b - 𝔞 a) := by
  ipra_norm [twice]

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

example (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle u v := by
  ipra_zle2 2 * zsl h

example (φ : Fm PTm n) (h : Γ ⊢[PRAAx] le one zero) : Γ ⊢[PRAAx] φ := by
  ipra_absurd sl h

example (φ : Fm PTm n) (h : Γ ⊢[PRAAx] zle (twice u + ZT.ofNat one) (u + u)) : Γ ⊢[PRAAx] φ := by
  ipra_absurd [twice] zsl h

end LeanProofs.IPRA.Checks.CertificateTacticsTests
