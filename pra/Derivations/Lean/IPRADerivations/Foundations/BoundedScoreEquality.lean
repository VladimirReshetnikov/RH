import IPRADerivations.Foundations.BoundedRowOptimality

/-! # Two searches certify equality on every eligible edge of a relation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {K : PTm 2} {N x : PTm n} {P Q : Fm PTm (n+2)}

theorem onPairs_map (h : Γ ⊢[PRAAx] onPairs K N x P)
    (f : ∀ {Δ : List (Fm PTm (n+2))}, (Δ ⊢[PRAAx] P) → (Δ ⊢[PRAAx] Q)) :
    Γ ⊢[PRAAx] onPairs K N x Q :=
  .allI (.impI (.impI (.allI (.impI (.impI (f (step_of_all (step_of_all h))))))))

def equalScores (A : BFm (n+2)) (s : PTm (n+1)) :=
  formula A ⟶ Syn.shift s ≐ Syn.subst holdSecond s

theorem preferred_iff_equal (A : BFm (n+2)) (K : PTm 2) (N x : PTm n) (s : PTm (n+1)) :
    Γ ⊢[PRAAx] Fm.iff (onRows K N x (preferred A A K N x s)) (onPairs K N x (equalScores A s)) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · apply onPairs_map (pairs_of_preferred (A := A) (B := A) (s := s) .hyp0)
    intro Δ h
    exact .impI (le_antisymm (h.andE₁.wk.impE .hyp0) (h.andE₂.wk.impE .hyp0))
  · apply preferred_of_pairs
    apply onPairs_map (P := equalScores A s) .hyp0
    intro Δ h
    exact .andI (.impI (le_congr (.eqRefl _) (h.wk.impE .hyp0) (le_refl _)))
      (.impI (le_congr (.eqRefl _) (h.wk.impE .hyp0).eqSymm (le_refl _)))

#print axioms preferred_iff_equal

end LeanProofs.IPRA.Foundations.BoundedSyntax
