import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPackEquality
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence
import IPRADerivations.Algebra.FiniteSeries.WordFieldCode

/-! A canonical vector for a word in the finite field.

Multiplying a decoded vector by the unit fixes its residue and gives
a normalized coefficient, without assuming any decoding conventions
about the parts of the vector outside the live range. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldCode (p F S x : PTm n) :=
  monicPower p F (polynomial p F) S (residueWordVector p F x) one
ipra_subst fieldCode [subst_monicPower,subst_polynomial,residueWordVector,subst_digitRows]

theorem field_power_normalized (p F S X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] scalarVector p F one (monicPower p F (polynomial p F) S X k) ≐
      monicPower p F (polynomial p F) S X k :=
  one_fixes_power p F _ S X k hp.andE₁ hF (field_fits p F hp)

theorem field_unit_normalized (p F S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] scalarVector p F one (unit (monicPacket p F (polynomial p F) S)) ≐
      unit (monicPacket p F (polynomial p F) S) :=
  coeff_unit_one p F _ S hp.andE₁ hF (field_fits p F hp)

theorem field_code_read (p F S x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F)) :
    Γ ⊢[PRAAx] packResidueVector p F (fieldCode p F S x) ≐ x :=
  WordPacket.field_code_read S x (WordField.first_valid hp hF) (field_relation p F hp hF) hx

theorem field_code_power (p F S x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F)) :
    Γ ⊢[PRAAx] packResidueVector p F (monicPower p F (polynomial p F) S (fieldCode p F S x) k) ≐
      WordField.power p F (firstMonicIrreducibleWord p F) x k :=
  WordPacket.field_code_power S x k (WordField.first_valid hp hF) (field_relation p F hp hF) hx

theorem field_code_period (p F S x m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hx : Γ ⊢[PRAAx] lt x (pw p F))
    (period : Γ ⊢[PRAAx] WordField.power p F (firstMonicIrreducibleWord p F) x m ≐ one) :
    Γ ⊢[PRAAx] monicPower p F (polynomial p F) S (fieldCode p F S x) m ≐
      unit (monicPacket p F (polynomial p F) S) :=
  WordPacket.field_code_period S x m (WordField.first_valid hp hF) (field_relation p F hp hF) hx period

#print axioms field_power_normalized
#print axioms field_unit_normalized
#print axioms field_code_read
#print axioms field_code_power
#print axioms field_code_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
