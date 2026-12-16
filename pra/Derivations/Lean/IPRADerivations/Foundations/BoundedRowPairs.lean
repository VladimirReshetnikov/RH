import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.BoundedPairSelection

/-! # Using a single row predicate on both sides of a filtered comparison -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm 2} {N x : PTm n}

def onRows (K : PTm 2) (N x : PTm n) (P : Fm PTm (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶ P)

theorem onRows_pair {P : Fm PTm (n+1)} (h : Γ ⊢[PRAAx] onRows K N x P) :
    Γ ⊢[PRAAx] onRows K N x (onRows K (Syn.shift N) (Syn.shift x)
      (Fm.shift P ⋏ P.subst holdSecond)) := by
  unfold onRows at *
  refine .allI (.impI (.impI ?_))
  have l := step_of_all h
  have right := (h.shift.wk2 (χ := neg (inst2 K (var 0) (Syn.shift x) ≐ zero))
    (ψ := lt (var 0) (Syn.shift N))).allOpen
  simp only [Fm.subst_imp,subst_lt,subst_neg,Fm.subst_eq,subst_inst2,PTm.subst_zero,
    BoundedFormulas.subst_up_shift'] at right
  refine .allI (.impI (.impI (.andI l.shift.wk2 ?_)))
  exact ((right.wk.impE Prf.hyp0).wk.impE Prf.hyp0)

theorem onRows_compare {P Q : Fm PTm (n+1)} {R S : Fm PTm (n+2)}
    (h : Γ ⊢[PRAAx] onRows K N x P)
    (data : Γ ⊢[PRAAx] onRows K N x (Q ⋏ onRows K (Syn.shift N) (Syn.shift x) R))
    (f : ∀ {Δ : List (Fm PTm (n+2))},
      (Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N))) →
      (Δ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N))) →
      (Δ ⊢[PRAAx] neg (inst2 K (var 1) (Syn.shift (Syn.shift x)) ≐ zero)) →
      (Δ ⊢[PRAAx] neg (inst2 K (var 0) (Syn.shift (Syn.shift x)) ≐ zero)) →
      (Δ ⊢[PRAAx] Fm.shift P) → (Δ ⊢[PRAAx] P.subst holdSecond) →
      (Δ ⊢[PRAAx] R) → (Δ ⊢[PRAAx] S)) :
    Γ ⊢[PRAAx] onRows K N x (Q ⋏ onRows K (Syn.shift N) (Syn.shift x) S) := by
  have both := step_of_all (onRows_pair h)
  have row := step_of_all data
  unfold onRows
  ipra_enter [hi,ki]
  refine .andI row.andE₁ ?_
  have terms := step_of_all both
  have d := step_of_all row.andE₂
  refine .allI (.impI (.impI (f (Order.shift_lt hi).wk2 .hyp1 ?_ .hyp0
    terms.andE₁ terms.andE₂ d)))
  have on := ki.shift
  simp only [Fm.shift, subst_neg, Fm.subst_eq, subst_inst2, PTm.subst_zero] at on
  exact on.wk2

theorem onRows_square {P : Fm PTm (n+1)} {S : Fm PTm (n+2)}
    (h : Γ ⊢[PRAAx] onRows K N x P)
    (f : ∀ {Δ : List (Fm PTm (n+2))},
      (Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N))) →
      (Δ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N))) →
      (Δ ⊢[PRAAx] neg (inst2 K (var 1) (Syn.shift (Syn.shift x)) ≐ zero)) →
      (Δ ⊢[PRAAx] neg (inst2 K (var 0) (Syn.shift (Syn.shift x)) ≐ zero)) →
      (Δ ⊢[PRAAx] Fm.shift P) → (Δ ⊢[PRAAx] P.subst holdSecond) →
      (Δ ⊢[PRAAx] S)) :
    Γ ⊢[PRAAx] onRows K N x (P ⋏ onRows K (Syn.shift N) (Syn.shift x) S) := by
  have both := step_of_all (onRows_pair h)
  have row := step_of_all h
  unfold onRows
  ipra_enter [hi,ki]
  refine .andI row ?_
  have terms := step_of_all both
  refine .allI (.impI (.impI (f (Order.shift_lt hi).wk2 .hyp1 ?_ .hyp0
    terms.andE₁ terms.andE₂)))
  have on := ki.shift
  simp only [Fm.shift, subst_neg, Fm.subst_eq, subst_inst2, PTm.subst_zero] at on
  exact on.wk2

#print axioms onRows_square
#print axioms onRows_pair
#print axioms onRows_compare

end LeanProofs.IPRA.Foundations.BoundedSyntax
