import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyUnit
import IPRADerivations.Algebra.FiniteSeries.OppositeUnits

/-! # The signed root relation gives the complementary factor

With I = m−1 the inverse J of the leading coefficient b determines
both the sign of the unit and the factor K with K P = p. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endomorphismComplement (q D I R S V J : PTm n) :=
  isogenyComplement q D I R S V (scalarVector q D (pred q) J)

theorem endomorphism_factor (q p D I R S U V P J m b : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (width : Γ ⊢[PRAAx] I ≐ monus m one)
    (fixed : Γ ⊢[PRAAx] monicMul q D R S (unit (monicPacket q D R S)) P ≐ P)
    (inv : Γ ⊢[PRAAx] monicMul q D R S J b ≐ unit (monicPacket q D R S))
    (root : Γ ⊢[PRAAx] sumVector q D (monicMul q D R S P J)
      (generatorPower q D R S (monus m one)) ≐ digitRows q D zero) :
    Γ ⊢[PRAAx] isogenyFactor q p D I R S P (endomorphismComplement q D I R S V J) := by
  have hq := packet.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have fac := coeff_associate_of_opposite q D R S P J b (MonicBasis.basis q D one) (monus m one)
    hq hD hR fixed inv root
  refine isogeny_factor_of_unit q p D I R S U V P (scalarVector q D (pred q) b)
    (scalarVector q D (pred q) J) packet ?_ (coeff_opposite_units _ _ _ _ _ _ (le_trans Common.one_le_two hq) hD inv)
  exact fac.eqTrans (mul_pair_congr _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) width.eqSymm) (.eqRefl _))

#print axioms endomorphism_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
