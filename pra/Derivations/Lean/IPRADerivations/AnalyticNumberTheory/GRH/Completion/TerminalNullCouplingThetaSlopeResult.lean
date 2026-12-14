import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectInverse
import IPRADerivations.Algebra.FiniteSeries.GeometricEquation

/-! # The computed quotient from a cleared linear equation

The same solution supplies the two gcd tests and determines the
projection of the computed answer. A multiplier in the projection
kernel can be removed by finite geometric inversion. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeResult (q p D I R S V j B E : PTm n) :=
  let A := slopeQuotient q p D (p+one) R S V (inst2 derivativeWeight j p) B
  slopeDivisible q p D (p+one) j B ⋏ scalarVector p I one A ≐ E
ipra_subst slopeResult [subst_slopeQuotient,subst_inst2,subst_slopeDivisible,subst_scalarVector]

theorem slope_result (p d D I R S U V j B E A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] scalarVector q D (inst2 derivativeWeight j p)
        (monicMul q D R S (generatorPower q D R S (p+one)) A) ≐ B)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    Γ ⊢[PRAAx] slopeResult (pw p (d+d)) p D I R S V j B E := by
  have pkt := packet_width _ _ _ _ _ _ _ _ _ packet (le_add_left _ _) wide
  have hi := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have div := slope_necessary p d j D (p+one) R S U V A B hp hj pkt eq
  have sol := slope_sufficient p d j D (p+one) R S U V B hp hj hd pkt red div
  exact .andI div ((slope_unique _ _ _ _ _ _ _ _ _ _ _ _ hp hj hd hi pkt
    (sol.eqTrans eq.eqSymm)).eqTrans read)

def clearedLinear (q p D R S j B N H : PTm n) :=
  let C := generatorPower q D R S (p+one)
  B ≐ sumVector q D (scalarVector q D (inst2 derivativeWeight j p) (monicMul q D R S C H))
    (monicMul q D R S N B)
ipra_subst clearedLinear [subst_generatorPower,subst_sumVector,subst_scalarVector,subst_inst2,subst_monicMul]

theorem slope_result_of_linear (p d D I R S U V j B N H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero)
    (eq : Γ ⊢[PRAAx] clearedLinear (pw p (d+d)) p D R S j B N H) :
    Γ ⊢[PRAAx] slopeResult (pw p (d+d)) p D I R S V j B (scalarVector p I one H) := by
  let q := pw p (d+d)
  let G := geometric q D R S N (D*(d+d))
  have hq := packet.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have nil := packet_nilpotent p (d+d) D I R S U V N packet z
  have inv := geometric_inverse q D R S N _ (le_trans Common.one_le_two hq) hD nil
  refine slope_result _ _ _ _ _ _ _ _ _ _ _ (monicMul q D R S G H) hp wide packet hj hd red ?_
    (project_inverse_action _ _ _ _ _ _ _ _ _ _ _ packet z inv)
  have sol := geometric_equation_scaled q D R S G N B (inst2 derivativeWeight j p)
    (generatorPower q D R S (p+one)) H hq hD hR inv eq
  exact sol.eqTrans ((monic_unit_action q D R S B hq hD hR).eqTrans red)

#print axioms slope_result
#print axioms slope_result_of_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
