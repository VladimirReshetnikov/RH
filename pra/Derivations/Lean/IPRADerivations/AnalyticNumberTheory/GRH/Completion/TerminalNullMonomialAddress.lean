import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDigits

/-! Every term of the lifted determinant is concentrated at the
original polynomial address times the common Frobenius power. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at)
open SourceCoefficientReductionPivotDigits (address_counts)
open TerminalFillingKronecker (labelRange substituted_exponent_bound)
open TerminalFillingPolynomialMinor (selectedLabelWord termAddress term_address_as_label_power_sum)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_term_address (p F S H J E T m s N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T)
    (labels : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m s) m) m N) :
    Γ ⊢[PRAAx] liftTerm p F S H (monomialMatrix p F J (succ T) E m) m s ≐
      coordinateVector F (pw p J * termAddress E (succ T) m (wordCode m s) m) := by
  let W := wordCode m s
  let A := selectedLabelWord E m W m
  have counts := address_counts E (succ T) m W N labels
  have small := substituted_exponent_bound _ T N (le_congr counts.andE₂.eqSymm (.eqRefl _) hm)
  have addr := lt_congr counts.andE₁ (.eqRefl _) small
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  have low := lt_of_lt_of_le (Order.mul_lt_mul_left pos addr) hF
  have e := (kronecker_word p J (succ T) A m N labels).eqTrans
    (congrMul (.eqRefl _) (term_address_as_label_power_sum E (succ T) m W m).eqSymm)
  refine (monomial_lift_term p F S H J (succ T) E m s).eqTrans ?_
  exact (label_product kroneckerBody p F S H A _ m hp (lt_congr e.eqSymm (.eqRefl _) low)).eqTrans
    (monomial_congr F e)

theorem monomial_term_at (p F S H J E T m s N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T)
    (labels : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m s) m) m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftTerm p F S H (monomialMatrix p F J (succ T) E m) m s) l ≐
      eqb l (pw p J * termAddress E (succ T) m (wordCode m s) m) :=
  (entry_congr (monomial_term_address p F S H J E T m s N hp hF hm labels) (.eqRefl l)).eqTrans
    (coordinate_vector_at _ _ _ hl)

#print axioms monomial_term_address
#print axioms monomial_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
