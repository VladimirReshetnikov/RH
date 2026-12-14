import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDecode

/-! Read the monic parameter algebra of precision one in the finite field.

The defining word is the prescribed lift. Specialize the precision
inside the arithmetic operations while retaining the polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_fits (p F : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (polynomial p F) (pw p F) :=
  lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl F) (pw_one p)) (fits _ hp)

theorem field_unit (p F S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (unit (monicPacket p F (polynomial p F) S)) ≐ one := by
  have h := pack_unit p F S hp hF
  change Γ ⊢[PRAAx] packResidueVector p F (unit (monicPacket (pw p one) F (polynomial p F) S)) ≐ one at h
  ipra_rw [pw_one p] at h using [subst_packResidueVector,subst_unit,subst_monicPacket]
  exact h

theorem field_sum (p F X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (sumVector p F X Y) ≐
      WordField.plus p F (packResidueVector p F X) (packResidueVector p F Y) := by
  have fields := packet_fields (Γ := Γ) p F zero
  have h := pack_sum p F zero X Y hp hF
  dsimp only at h fields
  ipra_rw [fields.andE₁,fields.andE₂] at h using [subst_packResidueVector,subst_sumVector]
  exact h

theorem field_product (p F S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (monicMul p F (polynomial p F) S X Y) ≐
      WordField.mul p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) (packResidueVector p F Y) := by
  have h := pack_product p F S X Y hp hF
  change Γ ⊢[PRAAx] packResidueVector p F (monicMul (pw p one) F (polynomial p F) S X Y) ≐
    WordField.mul p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) (packResidueVector p F Y) at h
  ipra_rw [pw_one p] at h using [subst_packResidueVector,subst_monicMul]
  exact h

theorem field_power (p F S X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] packResidueVector p F (monicPower p F (polynomial p F) S X k) ≐
      WordField.power p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) k := by
  have h := lift_power_read p F S zero X k hp hF
  change Γ ⊢[PRAAx] packResidueVector p F (monicPower (pw p one) F (polynomial p F) S X k) ≐
    WordField.power p F (firstMonicIrreducibleWord p F) (packResidueVector p F X) k at h
  ipra_rw [pw_one p] at h using [subst_packResidueVector,subst_monicPower]
  exact h

#print axioms field_fits
#print axioms field_unit
#print axioms field_sum
#print axioms field_product
#print axioms field_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
