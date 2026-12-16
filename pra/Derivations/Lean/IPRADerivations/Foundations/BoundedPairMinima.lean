import IPRADerivations.Foundations.BoundedPairSelection

/-! # Checking both directions of a finite comparison at a single row

A retained row passes when neither search improves its score. The two
predicates can differ, even on the same ordered pair of rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm (n+2))}

def enabled (K : PTm 2) (x i : PTm n) : BFm n :=
  .not (.eq (inst2 K i x) zero)

def preferred (A B : BFm (n+2)) (K : PTm 2) (N x : PTm n) (s : PTm (n+1)) : Fm PTm (n+1) :=
  s ≐ forwardMin (.and (enabled K (Syn.shift (Syn.shift x)) (var 0)) A)
    (Syn.subst holdSecond s) N s ⋏
  s ≐ reverseMin (.and (enabled K (Syn.shift (Syn.shift x)) (var 1)) B)
    (Syn.shift s) N s

theorem preferred_pair {A B : BFm (n+2)} {K : PTm 2} {N x : PTm n} {s : PTm (n+1)}
    (hi : Γ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N)))
    (hj : Γ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N)))
    (ki : Γ ⊢[PRAAx] formula (enabled K (Syn.shift (Syn.shift x)) (var 1)))
    (kj : Γ ⊢[PRAAx] formula (enabled K (Syn.shift (Syn.shift x)) (var 0)))
    (left : Γ ⊢[PRAAx] Fm.shift (preferred A B K N x s))
    (right : Γ ⊢[PRAAx] (preferred A B K N x s).subst holdSecond) :
    Γ ⊢[PRAAx] ((formula A ⟶ le (Syn.shift s) (Syn.subst holdSecond s)) ⋏
      (formula B ⟶ le (Syn.subst holdSecond s) (Syn.shift s))) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_congr left.andE₁.wk.eqSymm (.eqRefl _)
      (forwardMin_le (.and (enabled K (Syn.shift (Syn.shift x)) (var 0)) A)
        (Syn.subst holdSecond s) N s hj.wk (.andI kj.wk .hyp0))
  · exact le_congr right.andE₂.wk.eqSymm (.eqRefl _)
      (reverseMin_le (.and (enabled K (Syn.shift (Syn.shift x)) (var 1)) B)
        (Syn.shift s) N s hi.wk (.andI ki.wk .hyp0))

#print axioms preferred_pair

end LeanProofs.IPRA.Foundations.BoundedSyntax
