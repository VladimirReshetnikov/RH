import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.SubstCommand

/-! # Strict inequalities for three primitive trace moments

For the Jordan totients A = J₂(N), B = J₄(N), C = J₆(N), the moments
are A/12, (B+10A)/720 and (2C+21B+168A)/60480. Put all three over
the common denominator 60480. Only the order hypotheses on the three
inputs are needed for these comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C : PTm n}

def denom : PTm n := num 12 * num 60 * num 84
def s₁ (A : PTm n) := num 84 * (num 60 * A)
def s₂ (A B : PTm n) := num 84 * (B + num 10*A)
def s₃ (A B C : PTm n) := two*C + num 21*B + num 168*A

ipra_subst [denom,s₁,s₂,s₃]

theorem denom_positive : Γ ⊢[PRAAx] le one (denom : PTm n) := by
  ipra_le [denom] 60479

theorem first_positive (hA : Γ ⊢[PRAAx] le (num 6) A) :
    Γ ⊢[PRAAx] lt zero (s₁ A) := by
  ipra_le [s₁] 5040 * sl hA + 30239

/-- The next weighted moment 4S₂ − S₁ is positive. -/
theorem shift_positive (hA : Γ ⊢[PRAAx] le (num 6) A)
    (hB : Γ ⊢[PRAAx] le (A*A) B) :
    Γ ⊢[PRAAx] lt (s₁ A) (num 4*s₂ A B) := by
  ipra_le [s₁,s₂] 336 * (sl hB + 𝔞 A * sl hA + sl hA) + 2015

/-- The gap 60480 (4S₃ − S₁ S₂) is strictly positive. -/
theorem even_gap (hA : Γ ⊢[PRAAx] le (num 6) A)
    (hB : Γ ⊢[PRAAx] le (A*A) B) (hC : Γ ⊢[PRAAx] le (A*B) C) :
    Γ ⊢[PRAAx] lt (num 7*A*(B+num 10*A)) (num 4*s₃ A B C) := by
  ipra_le [s₃] 7*sl hC + 𝔞 C + 70*sl hB + 14*𝔞 B + 672*sl hA + 4031

/-- The corresponding odd gap after cancellation of the linear B terms. -/
theorem odd_gap (hA : Γ ⊢[PRAAx] le (num 6) A) (hC : Γ ⊢[PRAAx] le (A*B) C) :
    Γ ⊢[PRAAx] lt (num 28*A*B + num 672*A) (num 32*C + num 140*A*A) := by
  ipra_le 28*sl hC + 4*𝔞 C + 140*𝔞 A*sl hA + 168*sl hA + 1007

/-- S₁ S₂ < 4S₃ with both sides multiplied by the squared denominator. -/
theorem even_strict (hA : Γ ⊢[PRAAx] le (num 6) A)
    (hB : Γ ⊢[PRAAx] le (A*A) B) (hC : Γ ⊢[PRAAx] le (A*B) C) :
    Γ ⊢[PRAAx] lt (s₁ A*s₂ A B) (num 4*denom*s₃ A B C) := by
  ipra_le [s₁,s₂,s₃,denom] 60480 * sl (even_gap hA hB hC) + 60479

/-- S₁(4S₂ − S₁) < 4(4S₃ − S₂) after clearing denominators
and moving both subtracted terms to the opposite side. -/
theorem odd_strict (hA : Γ ⊢[PRAAx] le (num 6) A) (hC : Γ ⊢[PRAAx] le (A*B) C) :
    Γ ⊢[PRAAx] lt (s₁ A*(num 4*s₂ A B) + num 4*denom*s₂ A B)
      (num 4*denom*(num 4*s₃ A B C) + s₁ A*s₁ A) := by
  ipra_le [s₁,s₂,s₃,denom] 60480 * sl (odd_gap hA hC) + 60479

/-- The odd inequality with natural differences for both weighted moments. -/
theorem odd_monus (hA : Γ ⊢[PRAAx] le (num 6) A)
    (hB : Γ ⊢[PRAAx] le (A*A) B) (hC : Γ ⊢[PRAAx] le (A*B) C) :
    Γ ⊢[PRAAx] lt (s₁ A * monus (num 4*s₂ A B) (s₁ A))
      (num 4*denom * monus (num 4*s₃ A B C) (s₂ A B)) := by
  have exact₁ := eq_add_of_le (le_of_lt (shift_positive hA hB))
  have upper := Common.le_add_monus (Γ := Γ) (num 4*s₃ A B C) (s₂ A B)
  ipra_le sl (odd_strict hA hC) + 4 * 𝔞 (denom : PTm n) * sl upper with
    𝔞 (s₁ A) * natEq exact₁

#print axioms denom_positive
#print axioms first_positive
#print axioms shift_positive
#print axioms even_gap
#print axioms odd_gap
#print axioms even_strict
#print axioms odd_strict
#print axioms odd_monus

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments
