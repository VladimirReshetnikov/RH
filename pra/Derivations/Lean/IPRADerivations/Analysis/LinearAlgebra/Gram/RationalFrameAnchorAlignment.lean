import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLattices

/-! # Compare two sets of coordinates using a shared representative -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : FrameLattices} {x y a : PTm n}

private theorem same_left (l : Γ ⊢[PRAAx] a ≐ x) (r : Γ ⊢[PRAAx] a ≐ y) :
    Γ ⊢[PRAAx] y ≐ x := r.eqSymm.eqTrans l

private theorem same_right (l : Γ ⊢[PRAAx] x ≐ a) (r : Γ ⊢[PRAAx] y ≐ a) :
    Γ ⊢[PRAAx] x ≐ y := l.eqTrans r.eqSymm

private theorem both {A B D E F G : Fm PTm n}
    (first : (Γ ⊢[PRAAx] A) → (Γ ⊢[PRAAx] D) → (Γ ⊢[PRAAx] F))
    (second : (Γ ⊢[PRAAx] B) → (Γ ⊢[PRAAx] E) → (Γ ⊢[PRAAx] G))
    (l : Γ ⊢[PRAAx] A ⋏ B) (r : Γ ⊢[PRAAx] D ⋏ E) :
    Γ ⊢[PRAAx] F ⋏ G :=
  .andI (first l.andE₁ r.andE₁) (second l.andE₂ r.andE₂)

theorem aligned_via :
    (Γ ⊢[PRAAx] C.aligned x a) → (Γ ⊢[PRAAx] C.aligned y a) → (Γ ⊢[PRAAx] C.aligned x y) := by
  repeat' first | exact same_left | exact same_right | apply both

#print axioms aligned_via

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
