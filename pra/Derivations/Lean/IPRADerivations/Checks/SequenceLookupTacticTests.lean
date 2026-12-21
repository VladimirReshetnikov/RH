import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Tests for reading entries of coded sequences -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceLookupTests

open_ipra
open MasterCertificate (sequence entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j N : PTm n}

private def body : PTm 2 := fstT (var 1) + var 0 * sndT (var 1)

private def progression (a d N : PTm n) := sequence body N (pairT a d)

theorem progression_at (a d : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (progression a d N) i ≐ a + i*d := by
  ipra_seq hi [body]

example (a d : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] (entry (progression a d N) i ≐ a + i*d) ⋏
      (entry (progression a d N) j ≐ a + j*d) := by
  refine .andI ?_ ?_
  · fail_if_success ipra_seq hj [body]
    ipra_seq hi [body]
  · ipra_seq hj [body]

example (a d x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hx : Γ ⊢[PRAAx] x ≐ pairT a d) :
    Γ ⊢[PRAAx] entry (sequence body N x) i ≐ a + i*d := by
  ipra_seq hi [body] with [hx]

example (x : PTm n) : Γ ⊢[PRAAx] entry (sequence (var 0 + var 1) one x) zero ≐ zero + x := by
  ipra_seq (le_refl one)

private def nested (f : PTm 2) : PTm 2 :=
  inst2 f (fstT (var 1) + var 0) (sndT (var 1))

theorem nested_at (f : PTm 2) (a b z : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] inst2 f (a+i) b ≐ z) :
    Γ ⊢[PRAAx] entry (sequence (nested f) N (pairT a b)) i ≐ z := by
  ipra_seq hi [nested, subst_inst2]
  exact h

#print axioms progression_at
#print axioms nested_at

end LeanProofs.IPRA.Foundations.SequenceLookupTests
