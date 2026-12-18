import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleCoverage

/-! # Lower bounds for words with at least one marked letter

The number of such words increases with both the alphabet size and
the number of marked letters. No comparison between the two counts
of *unmarked* letters is needed. The scaled form permits uniform
rational lower weights for individual letters. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.TupleCoverage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gap_step (x y a b s : PTm n)
    (ordered : Γ ⊢[PRAAx] le y x) (inside : Γ ⊢[PRAAx] le b a)
    (upper : Γ ⊢[PRAAx] le x a) (gap : Γ ⊢[PRAAx] le (x+b) (a+y))
    (ih : Γ ⊢[PRAAx] le (pw x s+pw b s) (pw a s+pw y s)) :
    Γ ⊢[PRAAx] le (pw x (succ s)+pw b (succ s)) (pw a (succ s)+pw y (succ s)) := by
  have u := pw_le_pw s upper
  have l := pw_le_pw s ordered
  ipra_rw* [pw_succ]
  ipra_le 𝔞 b*sl ih + sl u*sl inside + sl l*sl upper + 𝔞 (pw y s)*sl gap

private theorem ordered_gap (x y a b s : PTm n)
    (h : Γ ⊢[PRAAx] le y x) (inside : Γ ⊢[PRAAx] le b a)
    (upper : Γ ⊢[PRAAx] le x a) (gap : Γ ⊢[PRAAx] le (x+b) (a+y)) :
    Γ ⊢[PRAAx] le (pw x s+pw b s) (pw a s+pw y s) := by
  ipra_induct_upto s
  · ipra_rw* [pw_zero]
    exact le_refl _
  · ipra_step [ih,hi] with [h,inside,upper,gap]
    exact gap_step _ _ _ _ _ h inside upper gap ih

/-- If x ≤ a and x−y ≤ a−b, then x^s−y^s ≤ a^s−b^s. -/
theorem power_gap (x y a b s : PTm n)
    (inside : Γ ⊢[PRAAx] le b a)
    (upper : Γ ⊢[PRAAx] le x a) (gap : Γ ⊢[PRAAx] le (x+b) (a+y)) :
    Γ ⊢[PRAAx] le (pw x s+pw b s) (pw a s+pw y s) := by
  ipra_cases (le_total y x) as [h,h] with [inside,upper,gap]
  · exact ordered_gap _ _ _ _ _ h inside upper gap
  · ipra_le sl (pw_le_pw s h) + sl (pw_le_pw s inside)

/-- A rational lower weight w/D on a letters, of which j are marked.
The number of unmarked letters is bounded by c. The actual alphabet has
A letters, including C marked and B unmarked. -/
theorem weighted_gap (a c j m w D A B C s : PTm n)
    (cover : Γ ⊢[PRAAx] le a (j+c))
    (all : Γ ⊢[PRAAx] le (m*(a*w)) (A*D))
    (marked : Γ ⊢[PRAAx] le (m*(j*w)) (C*D))
    (split : Γ ⊢[PRAAx] B+C ≐ A) :
    Γ ⊢[PRAAx] le (pw m s*(pw a s*pw w s)+pw B s*pw D s)
      (pw A s*pw D s+pw m s*(pw c s*pw w s)) := by
  ipra_rw [split.eqSymm] at all
  have h := power_gap (Γ := Γ) (m*(a*w)) (m*(c*w)) ((B+C)*D) (B*D) s
    (by ipra_le 𝔞 C*𝔞 D) all (by ipra_le 𝔞 m*𝔞 w*sl cover + sl marked)
  ipra_rw* [pw_mul_bases] at h
  ipra_rw [split] at h
  exact h

/-- Subtract the lower estimate from the ambient size. Here r is the
size of the marked words and R can be any part of the remainder. -/
theorem weighted_discard (a c j m w D A B C s r R : PTm n)
    (cover : Γ ⊢[PRAAx] le a (j+c))
    (all : Γ ⊢[PRAAx] le (m*(a*w)) (A*D))
    (marked : Γ ⊢[PRAAx] le (m*(j*w)) (C*D))
    (split : Γ ⊢[PRAAx] B+C ≐ A)
    (words : Γ ⊢[PRAAx] r+pw B s ≐ pw A s)
    (total : Γ ⊢[PRAAx] le (R+r) (pw m s)) :
    Γ ⊢[PRAAx] le (R*pw D s+pw m s*(monus (pw a s) (pw c s)*pw w s)) (pw m s*pw D s) := by
  have h := weighted_gap _ _ _ _ _ _ _ _ _ s cover all marked split
  ipra_rw [words.eqSymm] at h
  ipra_cases (le_total (pw c s) (pw a s)) as [e,e] with [h,total]
  · ipra_rw [eq_add_of_le e] at h
    ipra_le sl h + 𝔞 (pw D s)*sl total
  · have z : _ ⊢[PRAAx] monus (pw a s) (pw c s) ≐ zero := e
    ipra_rw [z]
    ipra_le 𝔞 (pw D s)*(sl total + 𝔞 r)

#print axioms power_gap
#print axioms weighted_gap
#print axioms weighted_discard

end LeanProofs.IPRA.Analysis.TupleCoverage
