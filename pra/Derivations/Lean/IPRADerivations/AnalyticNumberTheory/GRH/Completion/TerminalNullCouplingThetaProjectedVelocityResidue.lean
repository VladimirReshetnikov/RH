import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedVelocity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaVelocityResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar
import IPRADerivations.Algebra.FiniteSeries.VelocityLeading

/-! # The exceptional projected velocity coefficient vanishes modulo p

The row before p² in T' = p B(T) sees only the tangent. Combine
this identity with the existing scalar test at p². -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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

theorem projected_velocity_residue (p d D R S U V a C E : PTm n)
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
    Γ ⊢[PRAAx] scalarVector p D one (entry (projectedVelocity q D I R S d a E) I) ≐
      digitRows p D zero := by
  let k := d+d
  let q := pw p k
  let I := inertDegree p
  let T := curveParameter p k D I R S d a
  let B := projectedVelocity q D I R S d a E
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have hi : Γ ⊢[PRAAx] lt I d := le_congr (inert_square p hp).eqSymm (.eqRefl _) hm
  have hd := le_trans hI (le_of_lt hi)
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have step := projected_velocity_step p k D I R S d a E I hp hq hD hR hd hI he change hi
  have lead := velocity_leading q D R S p d I T B hq hD hR hI (le_of_lt hi) init.andE₁ init.andE₂
    (congruence_part_support _ _ _ _ _ _) step
  have act := (scalar_right_congr q D (pw p (succ I))
    (monic_unit_action q D R S (entry B I) hq hD hR)).eqTrans
    (scalar_vector_multiply q D _ _ _ pos)
  refine velocity_residue p d D I R S a C _ hp hi test ?_
  have exp := (inert_square p hp).eqTrans (Common.pw_two p).eqSymm
  have norm : Γ ⊢[PRAAx] scalarVector q D (pw p (succ I)) (entry B I) ≐
      scalarVector q D (succ I) (entry T (succ I)) := by
    refine Prf.eqTrans ?_ (act.eqSymm.eqTrans lead)
    ipra_rw [Common.mul_one_right] using [subst_scalarVector]
  refine norm.eqTrans ?_
  exact scalar_residue_congr _ _ _ _ _ pos (congrAp2 remF exp (.eqRefl _))

#print axioms projected_velocity_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
