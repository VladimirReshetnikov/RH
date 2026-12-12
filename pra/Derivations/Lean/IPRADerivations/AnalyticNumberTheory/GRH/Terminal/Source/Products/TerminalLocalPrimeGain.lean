import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Analysis.Names.LogisticName
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Core.OrderTactics

/-! The prime-power summands of the local gain have an exact rational
readback and a finite support at the far cutoff. The degree of the
ramified local valuation is paid by a common factor of two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrimeGain

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Analysis.LogisticName (monus_scale)
open LeanProofs.IPRA.Common (one_le_two pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Twice the ramification factor on a positive partner exponent. At
the ramified prime it is one. At inert primes it is two for odd
exponents. The remaining exponents have factor zero. -/
def multiplicity (d p e : PTm n) :=
  let ramified := eqb p d
  sg e*(ramified+monus one ramified*two*(inst2 quadM p d*par e))

/-- At common scale `F`, the positive part of (Y/p^e-W).
The two integers (Y,W) use the same weight denominator. -/
def positivePart (p e Y W F : PTm n) :=
  monus (quo F (pw p e)*Y) (F*W)

def row (d p e Y W F : PTm n) :=
  multiplicity d p e*positivePart p e Y W F

/-- When the prime power is in the factorial, division is exact.
This is the cleared rational value of the source positive part. -/
theorem positive_part_read (p e Y W X : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] le (pw p e) X) :
    Γ ⊢[PRAAx] pw p e*positivePart p e Y W (fact X) ≐
      fact X*monus Y (pw p e*W) := by
  let q := pw p e
  let F := fact X
  have qpos := pos_of_one_le (pw_one_le hp e)
  have divides := Primes.dvd_fact (le_congr qpos (.eqRefl _) hX)
  have exactQ : Γ ⊢[PRAAx] q*quo F q ≐ F :=
    (congrMul qpos (congrAp2 quoF (.eqRefl F) qpos)).eqTrans (eq_of_dvd divides).eqSymm
  unfold positivePart
  rw [show pw p e = q from rfl,show fact X = F from rfl]
  refine (monus_scale _ _ q).eqSymm.eqTrans ?_
  have hLeft := (mul_assoc q (quo F q) Y).eqSymm.eqTrans (congrMul exactQ (.eqRefl Y))
  have hRight : Γ ⊢[PRAAx] q*(F*W) ≐ F*(q*W) := by ipra_ring
  exact (congrMonus hLeft hRight).eqTrans (monus_scale Y (q*W) F)

/-- At or beyond the far cutoff, the allowed weight already pays the
entire positive part. The argument applies at any common scale. -/
theorem zero_at_cutoff (p e Y W F X : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] le X (pw p e))
    (hW : Γ ⊢[PRAAx] le Y (X*W)) :
    Γ ⊢[PRAAx] positivePart p e Y W F ≐ zero := by
  let q := pw p e
  let c := quo F q
  have bound := mul_le_mul_left c (le_trans hW (mul_le_mul_right W hX))
  have pay := mul_le_mul_right W (Division.quo_mul_le (x := F) (pos_of_one_le (pw_one_le hp e)))
  exact le_trans (le_congr (.eqRefl _) (mul_assoc c q W).eqSymm bound) pay

/-- All exponent indices at or above the binary length of the far
cutoff give a zero row. -/
theorem zero_at_exponent (d p e Y W F X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hW : Γ ⊢[PRAAx] le Y (X*W))
    (large : Γ ⊢[PRAAx] le (binaryLength X) e) :
    Γ ⊢[PRAAx] row d p e Y W F ≐ zero := by
  have cut := le_trans (binary_length_correct X).andE₁
    (le_trans (pw_le_pw_exp one_le_two large) (pw_le_pw e hp))
  exact (congrMul (.eqRefl _) (zero_at_cutoff p e Y W F X (le_trans one_le_two hp) cut hW)).eqTrans
    (mul_zero _)

#print axioms positive_part_read
#print axioms zero_at_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrimeGain
