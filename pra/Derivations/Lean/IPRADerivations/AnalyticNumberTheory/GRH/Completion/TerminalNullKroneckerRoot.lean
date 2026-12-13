import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDecode

/-! The reduced exponent J−e gives an exact root at arbitrary lift
precision. Its packed reduction is the inverse Frobenius computed by
the finite field routine, including for e exceeding the field degree. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open WordField (conjugate subst_conjugate)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_monomial (p F i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] packResidueVector p F (coordinateVector F i) ≐ pw p i := by
  ipra_rw [monomial_decode p F i hp.andE₁] using [subst_packResidueVector]
  exact pack_decode p F _ hp (pw_lt_exp hp.andE₁ hi)

theorem kronecker_lift_root (p J e b F S H i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le e J)
    (low : Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) F) :
    Γ ⊢[PRAAx] liftPower p F S H (coordinateVector F (kroneckerWeight p (monus J e) b i))
      (pw p e) ≐ coordinateVector F (kroneckerWeight p J b i) := by
  have scaled := (mul_comm _ _).eqTrans (kronecker_root p J e b i he)
  exact (lift_power_monomial p F S H _ _ hp
    (lt_congr scaled.eqSymm (.eqRefl _) low)).eqTrans (monomial_congr F scaled)

theorem kronecker_smaller (p J e b F i : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (low : Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) F) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p (monus J e) b i) F :=
  lt_of_le_of_lt (mul_le_mul_right _ (pw_le_pw_exp hp (Common.monus_le_self J e))) low

theorem kronecker_frob_word (p J e b F i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le e J)
    (low : Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) F) :
    Γ ⊢[PRAAx] conjugate p F (firstMonicIrreducibleWord p F)
      (pw p (kroneckerWeight p (monus J e) b i)) e ≐ pw p (kroneckerWeight p J b i) := by
  have hF := le_trans (Common.one_le_succ _) low
  have hi := kronecker_smaller p J e b F i (le_trans Common.one_le_two hp.andE₁) low
  have read := lift_power_read p F zero zero (coordinateVector F (kroneckerWeight p (monus J e) b i))
    (pw p e) hp hF
  ipra_rw [kronecker_lift_root p J e b F zero zero i hp he low,
    packed_monomial p F _ hp low,packed_monomial p F _ hp hi] at read
    using [subst_packResidueVector,WordField.subst_power]
  exact read.eqSymm

theorem kronecker_root_word (p J e b F i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le e J)
    (low : Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) F) :
    Γ ⊢[PRAAx] frobRoot p F (firstMonicIrreducibleWord p F)
      (pw p (kroneckerWeight p J b i)) e ≐ pw p (kroneckerWeight p (monus J e) b i) := by
  have hF := le_trans (Common.one_le_succ _) low
  have hi := kronecker_smaller p J e b F i (le_trans Common.one_le_two hp.andE₁) low
  ipra_rw [← kronecker_frob_word p J e b F i hp he low] using [subst_frobRoot]
  exact root_frob (WordField.first_valid hp hF) (pw_lt_exp hp.andE₁ hi) e

#print axioms packed_monomial
#print axioms kronecker_lift_root
#print axioms kronecker_smaller
#print axioms kronecker_frob_word
#print axioms kronecker_root_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
