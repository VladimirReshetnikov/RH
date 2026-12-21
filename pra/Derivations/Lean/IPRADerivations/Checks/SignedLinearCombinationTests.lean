import IPRADerivations.Core.SignedLinearCombination

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.SignedLinearCombinationTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y u v : ZT n}

example (h : Γ ⊢[PRAAx] ZT.eq x y) (g : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] ZT.eq (x - u) (y - v) := by
  fail_if_success ipra_zlc h + g
  ipra_zlc h - g

example (h : Γ ⊢[PRAAx] ZT.eq x y) (g : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] ZT.eq (x + x + v) (y + y + u) := by
  ipra_zlc -g + 2 * h

private def twice (z : ZT n) := z + z

example (h : Γ ⊢[PRAAx] ZT.eq x y ⋏ ZT.eq y v) :
    Γ ⊢[PRAAx] ZT.eq (twice x) (twice v) := by
  ipra_zlc [twice] 2 * (h.andE₁ + h.andE₂)

end LeanProofs.IPRA.Checks.SignedLinearCombinationTests
