import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialExcess
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Core.OrderTactics

/-! The prime-power summands of the local gain have an exact rational
readback and a finite support at the far cutoff. The degree of the
ramified local valuation is paid by a common factor of two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrimeGain

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Common (one_le_two)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Twice the ramification factor on a positive partner exponent. At
the ramified prime it is one. At inert primes it is two for odd
exponents. The remaining exponents have factor zero. -/
def multiplicity (d p e : PTm n) :=
  let ramified := eqb p d
  sg e*(ramified+monus one ramified*two*(inst2 quadM p d*par e))

export LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess (positivePart positive_part_read zero_at_cutoff)

def row (d p e Y W F : PTm n) :=
  multiplicity d p e*positivePart p e Y W F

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
