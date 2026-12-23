import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.WordFieldEvaluation
import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence

/-! Read the monic parameter algebra of precision one in the finite field.

The defining word is the prescribed lift. Specialize the precision
inside the arithmetic operations while retaining the polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthResidueAdd (sumVector)
open HeckeColengthMonicWordLift (prescribed_monic_word_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_fits (p F : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (polynomial p F) (pw p F) :=
  lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl F) (pw_one p)) (fits _ hp)

theorem field_relation (p F : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] polynomial p F ≐ firstMonicIrreducibleWord p F :=
  prescribed_monic_word_one p F (le_trans Common.one_le_two hp.andE₁) (WordField.search_succeeds hp hF)

theorem field_unit (p F S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (unit (monicPacket p F (polynomial p F) S)) ≐ one :=
  WordPacket.pack_unit S (WordField.first_valid hp hF) (field_relation p F hp hF)

theorem field_sum (p F X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (sumVector p F X Y) ≐
      WordField.plus p F (packResidueVector p F X) (packResidueVector p F Y) :=
  LeanProofs.IPRA.Algebra.FiniteFields.pack_sum_vector p F X Y (WordField.pos (WordField.first_valid hp hF))

theorem field_product (p F S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (monicMul p F (polynomial p F) S X Y) ≐
      WordField.mul p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) (packResidueVector p F Y) :=
  WordPacket.pack_product S X Y (WordField.first_valid hp hF) (field_relation p F hp hF)

theorem field_power (p F S X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (monicPower p F (polynomial p F) S X k) ≐
      WordField.power p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) k :=
  WordPacket.pack_power S X k (WordField.first_valid hp hF) (field_relation p F hp hF)

#print axioms field_fits
#print axioms field_relation
#print axioms field_unit
#print axioms field_sum
#print axioms field_product
#print axioms field_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
