import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDifferentials
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedVelocityResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInverseDigit

/-! # Divisibility of the exceptional inverse coefficient

At the first positive multiple of the period the reciprocal
identity involves only the two endpoints. The existing velocity
residue thus covers the exceptional denominator in the double sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalJetExponential (inertDegree inert_square)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_omega_residue (p d D R S U V a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (inertDegree p) R S U V)
    (hm : Γ ⊢[PRAAx] le (p*p) d)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    let q := pw p (d+d)
    let I := inertDegree p
    Γ ⊢[PRAAx] scalarVector p D one (entry (projectedOmega q D I R S d a E) I) ≐
      digitRows p D zero := by
  let k := d+d
  let q := pw p k
  let I := inertDegree p
  have hq := packet.andE₂.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have hi : Γ ⊢[PRAAx] lt I d := le_congr (inert_square p hp).eqSymm (.eqRefl _) hm
  have hd := le_trans hI (le_of_lt hi)
  have hB := projected_velocity_initial q D I R S d a E hq hD hR hd he
  have hW := projected_omega_initial q D I R S d a E hq hD hR hd he
  have inv := projected_omega_mul q D I R S d a E hq hD hR hd he
  have z := projected_velocity_residue p d D R S U V a C E hp packet hm he change test
  exact inverse_digit_residue q p D R S (succ d) I _ _ (le_trans Common.one_le_two packet.andE₁)
    hq packet.andE₂.andE₂.andE₁ hD hR hI (Common.lt_succ_of_le (le_of_lt hi))
    (congruence_part_support _ _ _ _ _ _) hB hW inv z

#print axioms projected_omega_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
