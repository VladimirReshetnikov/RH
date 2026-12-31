import ConciseIPRA.Deduction

/-! # Equivalence under a premise

These rules work for any theory. The last two use a proof or a
refutation of the guard supplied by the caller. -/

set_option autoImplicit false

namespace LeanProofs.ConciseIPRA.Prf

open scoped Fm

variable {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}
  {Γ : List (Fm T n)} {φ ψ χ θ : Fm T n}

theorem iffImpUnder (h : φ :: Γ ⊢[Ax] Fm.iff ψ χ) :
    Γ ⊢[Ax] Fm.iff (φ ⟶ ψ) (φ ⟶ χ) := by
  have e := Prf.impI h
  exact .iffI
    (.impI (.impI ((e.wk.wk.impE hyp0).iffMp (hyp1.impE hyp0))))
    (.impI (.impI ((e.wk.wk.impE hyp0).iffMpr (hyp1.impE hyp0))))

theorem iffCasesLeft (p : Γ ⊢[Ax] φ) (h : Γ ⊢[Ax] Fm.iff ψ χ) :
    Γ ⊢[Ax] Fm.iff ψ ((φ ⟶ χ) ⋏ ((φ ⟶ Fm.bot) ⟶ θ)) :=
  .iffI (.impI (.andI (.impI (h.wk.wk.iffMp hyp1)) (.impI (.botE _ (hyp0.impE p.wk.wk)))))
    (.impI (h.wk.iffMpr (hyp0.andE₁.impE p.wk)))

theorem iffCasesRight (p : Γ ⊢[Ax] φ ⟶ Fm.bot) (h : Γ ⊢[Ax] Fm.iff ψ θ) :
    Γ ⊢[Ax] Fm.iff ψ ((φ ⟶ χ) ⋏ ((φ ⟶ Fm.bot) ⟶ θ)) :=
  .iffI (.impI (.andI (.impI (.botE _ (p.wk.wk.impE hyp0))) (.impI (h.wk.wk.iffMp hyp1))))
    (.impI (h.wk.iffMpr (hyp0.andE₂.impE p.wk)))

#print axioms iffImpUnder
#print axioms iffCasesLeft
#print axioms iffCasesRight

end LeanProofs.ConciseIPRA.Prf
