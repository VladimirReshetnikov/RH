import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPackEquality
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Existence

/-! A canonical vector for a word in the finite field.

Multiplying a decoded vector by the unit fixes its residue and gives
a normalized coefficient, without assuming any decoding conventions
about the parts of the vector outside the live range. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.Algebra.FiniteSeries (coeff_unit_one separatedFromOne subst_separatedFromOne separatedPowers subst_separatedPowers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldCode (p F S x : PTm n) :=
  monicPower p F (polynomial p F) S (residueWordVector p F x) one
ipra_subst fieldCode [subst_monicPower,subst_polynomial,residueWordVector,subst_digitRows]

theorem field_power_normalized (p F S X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] scalarVector p F one (monicPower p F (polynomial p F) S X k) ≐
      monicPower p F (polynomial p F) S X k :=
  (monic_unit_action p F _ S _ hp.andE₁ hF (field_fits _ _ hp)).eqSymm.eqTrans
    (monic_power_unit _ _ _ _ _ _ hp.andE₁ hF (field_fits _ _ hp))

theorem field_unit_normalized (p F S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] scalarVector p F one (unit (monicPacket p F (polynomial p F) S)) ≐
      unit (monicPacket p F (polynomial p F) S) :=
  coeff_unit_one p F _ S hp.andE₁ hF (field_fits _ _ hp)

theorem field_code_read (p F S x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F)) :
    Γ ⊢[PRAAx] packResidueVector p F (fieldCode p F S x) ≐ x := by
  refine (field_power p F S (residueWordVector p F x) one hp hF).eqTrans ?_
  ipra_rw [pack_decode _ _ _ hp hx] using [WordField.subst_power]
  exact WordField.at_one (WordField.first_valid hp hF) hx

theorem field_code_power (p F S x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F)) :
    Γ ⊢[PRAAx] packResidueVector p F (monicPower p F (polynomial p F) S (fieldCode p F S x) k) ≐
      WordField.power p F (firstMonicIrreducibleWord p F) x k := by
  refine (field_power p F S _ _ hp hF).eqTrans ?_
  ipra_rw [field_code_read _ _ _ _ hp hF hx] using [WordField.subst_power]

theorem field_code_period (p F S x m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F))
    (period : Γ ⊢[PRAAx] WordField.power p F (firstMonicIrreducibleWord p F) x m ≐ one) :
    Γ ⊢[PRAAx] monicPower p F (polynomial p F) S (fieldCode p F S x) m ≐
      unit (monicPacket p F (polynomial p F) S) :=
  monic_eq_of_pack_eq _ _ _ _ hp hF
    ((field_code_power p F S x m hp hF hx).eqTrans (period.eqTrans (field_unit p F S hp hF).eqSymm))
    (field_power_normalized _ _ _ _ _ hp hF) (field_unit_normalized _ _ _ hp hF)

#print axioms field_power_normalized
#print axioms field_unit_normalized
#print axioms field_code_read
#print axioms field_code_power
#print axioms field_code_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
