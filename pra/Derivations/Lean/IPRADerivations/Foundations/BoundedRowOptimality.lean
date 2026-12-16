import IPRADerivations.Foundations.BoundedRowReversal

/-! # The two bounded minimum tests characterize pairwise score comparisons -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {A B : BFm (n+2)} {K : PTm 2} {N x : PTm n} {s : PTm (n+1)}

def scoreBounds (A B : BFm (n+2)) (s : PTm (n+1)) :=
  (formula A ⟶ le (Syn.shift s) (Syn.subst holdSecond s)) ⋏
    (formula B ⟶ le (Syn.subst holdSecond s) (Syn.shift s))

theorem preferred_of_pairs (h : Γ ⊢[PRAAx] onPairs K N x (scoreBounds A B s)) :
    Γ ⊢[PRAAx] onRows K N x (preferred A B K N x s) := by
  have rev := onPairs_swap h
  simp only [scoreBounds,Fm.subst_and,Fm.subst_imp,subst_le,swap_shift,swap_hold] at rev
  have left := step_of_all (step_of_all h)
  have right := step_of_all (step_of_all rev)
  exact .allI (.impI (.impI (preferred_of_bounds
    (.allI (.impI (.impI left.andE₁))) (.allI (.impI (.impI right.andE₂))))))

theorem pairs_of_preferred (ok : Γ ⊢[PRAAx] onRows K N x (preferred A B K N x s)) :
    Γ ⊢[PRAAx] onPairs K N x (scoreBounds A B s) := by
  have both := onRows_square (S := scoreBounds A B s) ok (by
    intro Δ hi hj ki kj left right
    exact preferred_pair (A := A) (B := B) (K := K) (x := x) (s := s) hi hj ki kj left right)
  exact .allI (.impI (.impI (step_of_all both).andE₂))

theorem preferred_iff_bounds (A B : BFm (n+2)) (K : PTm 2) (N x : PTm n) (s : PTm (n+1)) :
    Γ ⊢[PRAAx] Fm.iff (onRows K N x (preferred A B K N x s)) (onPairs K N x (scoreBounds A B s)) :=
  .iffI (.impI (pairs_of_preferred .hyp0)) (.impI (preferred_of_pairs .hyp0))

#print axioms preferred_iff_bounds

end LeanProofs.IPRA.Foundations.BoundedSyntax
