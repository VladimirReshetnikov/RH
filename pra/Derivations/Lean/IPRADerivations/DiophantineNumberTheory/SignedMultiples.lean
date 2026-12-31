import IPRADerivations.DiophantineNumberTheory.SignedRemainders
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Core.BinderTactics

/-! # Testing signed multiples by exact division

For a positive modulus, zero remainder gives a signed quotient
witness. Conversely any signed witness suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n} {z w : ZT n}

theorem zero_of_multiple (q : ZT n) (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq z (ZT.ofNat P * q)) :
    Γ ⊢[PRAAx] remainder z P ≐ zero := by
  refine remainder_of_divmod _ _ _ q hp ?_ hp
  ipra_zlc e

theorem multiple_of_zero (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] remainder z P ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq z (ZT.ofNat P * quotient z P) := by
  ipra_lc ZT.toZ_eq (euclidean z P hp).andE₁ + natEq h

theorem zero_of_equal (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq z w) (h : Γ ⊢[PRAAx] remainder w P ≐ zero) :
    Γ ⊢[PRAAx] remainder z P ≐ zero := by
  refine zero_of_multiple (quotient w P) hp ?_
  ipra_zlc e + multiple_of_zero hp h

theorem zero_of_sub (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] remainder (z-w) P ≐ zero)
    (h : Γ ⊢[PRAAx] remainder w P ≐ zero) :
    Γ ⊢[PRAAx] remainder z P ≐ zero := by
  refine zero_of_multiple (quotient (z-w) P + quotient w P) hp ?_
  ipra_zlc multiple_of_zero hp e + multiple_of_zero hp h

/-- The entries may use unrelated signed encodings of the same difference. -/
theorem zero_iff_same_remainder {u v : ZT n} (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq z (u-v)) :
    Γ ⊢[PRAAx] Fm.iff (remainder z P ≐ zero) (remainder u P ≐ remainder v P) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hp,e]
    refine same_residue _ _ _ (quotient z P) hp ?_
    ipra_zlc multiple_of_zero hp h - e
  · ipra_enter [h] with [hp,e]
    refine zero_of_multiple (quotient u P - quotient v P) hp ?_
    ipra_zlc e + same_remainder_difference u v P hp h

#print axioms zero_iff_same_remainder

#print axioms zero_of_multiple
#print axioms multiple_of_zero
#print axioms zero_of_equal
#print axioms zero_of_sub

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
