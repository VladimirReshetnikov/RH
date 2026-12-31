import ConciseIPRA.Deduction

/-! # Equivalence under a premise

These rules work for any theory. The two case rules use a proof or a
refutation of the guard. The last rule distributes a guarded universal
quantifier over a conjunction. -/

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

theorem iffAndUnder (h : φ :: Γ ⊢[Ax] Fm.iff ψ χ) :
    Γ ⊢[Ax] Fm.iff (φ ⋏ ψ) (φ ⋏ χ) := by
  have e := Prf.impI h
  exact .iffI
    (.impI (.andI hyp0.andE₁ ((e.wk.impE hyp0.andE₁).iffMp hyp0.andE₂)))
    (.impI (.andI hyp0.andE₁ ((e.wk.impE hyp0.andE₁).iffMpr hyp0.andE₂)))

theorem iffCasesLeft (p : Γ ⊢[Ax] φ) (h : Γ ⊢[Ax] Fm.iff ψ χ) :
    Γ ⊢[Ax] Fm.iff ψ ((φ ⟶ χ) ⋏ ((φ ⟶ Fm.bot) ⟶ θ)) :=
  .iffI (.impI (.andI (.impI (h.wk.wk.iffMp hyp1)) (.impI (.botE _ (hyp0.impE p.wk.wk)))))
    (.impI (h.wk.iffMpr (hyp0.andE₁.impE p.wk)))

theorem iffCasesRight (p : Γ ⊢[Ax] φ ⟶ Fm.bot) (h : Γ ⊢[Ax] Fm.iff ψ θ) :
    Γ ⊢[Ax] Fm.iff ψ ((φ ⟶ χ) ⋏ ((φ ⟶ Fm.bot) ⟶ θ)) :=
  .iffI (.impI (.andI (.impI (.botE _ (p.wk.wk.impE hyp0))) (.impI (h.wk.wk.iffMp hyp1))))
    (.impI (h.wk.iffMpr (hyp0.andE₂.impE p.wk)))

theorem iffAllImpAnd (A B C : Fm T (n+1)) :
    Γ ⊢[Ax] Fm.iff (Fm.all (A ⟶ B ⋏ C)) (Fm.all (A ⟶ B) ⋏ Fm.all (A ⟶ C)) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · exact .andI (.allImpI Prf.hyp0.allImpOpen.andE₁) (.allImpI Prf.hyp0.allImpOpen.andE₂)
  · exact .allImpI (.andI Prf.hyp0.andE₁.allImpOpen Prf.hyp0.andE₂.allImpOpen)

#print axioms iffAllImpAnd
#print axioms iffImpUnder
#print axioms iffAndUnder
#print axioms iffCasesLeft
#print axioms iffCasesRight

end LeanProofs.ConciseIPRA.Prf
