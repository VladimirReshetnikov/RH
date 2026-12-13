import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClear

/-! Clearing the whole row preserves the signed valuation, including
when the common denominator contains more powers of p than the original
one. Transfer the final inequality back to the original input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalSupMetric (numeratorOf denominatorOf rationalCode rationalCode_numerator
  rationalCode_denominator subst_numeratorOf subst_denominatorOf rowDenominator
  inner_quotient_clears rowDenominator_positive)
open RationalNormalForm (denominator_positive)
open RationalArithmetic (represents)
open RationalPrimeValuation (nonzero value value_of_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clear_value (p R m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    Γ ⊢[PRAAx] nonzero (entry (clearRow R m) i) ⋏
      ZT.eq (RationalPrimeValuation.value p (entry (clearRow R m) i))
        (RationalPrimeValuation.value p (entry R i)) :=
  value_of_representation p _ _ _ hp hq (denominator_positive (entry R i)) (clear_represents R m i hi)

theorem estimate_of_clear (p J D I C d cost w fees R m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hq : Γ ⊢[PRAAx] nonzero (entry R i))
    (h : Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees (entry (clearRow R m) i)) :
    Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees (entry R i) := by
  have v := (clear_value p R m i hp hi hq).andE₂
  unfold clearedEstimate at *
  ipra_zle zsl h with -𝔞 (pw p J*D)*ZT.toZ_eq v

theorem change_multiplier (p H W V z y : PTm n) (eq : Γ ⊢[PRAAx] W ≐ V)
    (h : Γ ⊢[PRAAx] matchesJet p H V z y) : Γ ⊢[PRAAx] matchesJet p H W z y := by
  unfold matchesJet
  ipra_rw [eq] using [Foundations.GapDecision.subst_zabs]
  exact h

#print axioms clear_value
#print axioms estimate_of_clear
#print axioms change_multiplier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
