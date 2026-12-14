import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeResult
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation

/-! # Recover an exact slope quotient from a scaled comparison

Transfer the two gcd conditions from the proposed value. Compare
the resulting canonical solution with the proposed value after
multiplying by the complementary power of the generator, then
retain only the residue justified by the size bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_result_scaled (p d D I R S U V j B E A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (ht : Γ ⊢[PRAAx] le one t)
    (reserve : let q := pw p (d+d)
      Γ ⊢[PRAAx] dvd (gcd (inst2 derivativeWeight j p*p) q*t) q)
    (small : Γ ⊢[PRAAx] lt (t*inst2 derivativeWeight j p*p) (pw p (d+d)))
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] scalarVector q D t (scalarVector q D (inst2 derivativeWeight j p)
        (monicMul q D R S (generatorPower q D R S (p+one)) A)) ≐ scalarVector q D t B)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    Γ ⊢[PRAAx] slopeResult (pw p (d+d)) p D I R S V j B E := by
  let q := pw p (d+d)
  let c := inst2 derivativeWeight j p
  let C := generatorPower q D R S (p+one)
  let Z := slopeQuotient q p D (p+one) R S V c B
  have pkt := packet_width _ _ _ _ _ _ _ _ _ packet (le_add_left _ _) wide
  have hi := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have raw := slope_necessary p d j D (p+one) R S U V A _ hp hj pkt (.eqRefl _)
  have div := slope_divisible_of_scaled hp hj hq ht wide reserve eq raw
  have sol := slope_sufficient p d j D (p+one) R S U V B hp hj hd pkt red div
  have scaled := (scalar_vector_multiply q D t c (monicMul q D R S C Z) hq).eqSymm.eqTrans
    ((scalar_right_congr _ _ _ sol).eqTrans (eq.eqSymm.eqTrans
      (scalar_vector_multiply _ _ _ _ _ hq)))
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ ht (derivative_weight_pos p j hp hj))
    (le_trans Common.one_le_two hp.andE₁)
  exact .andI div ((packet_scalar_cancel p (d+d) D I (t*c*p) Z A hp pos small hi
    (replace_generator_factor _ _ _ _ _ _ _ _ _ _ _ pkt scaled)).eqTrans read)

#print axioms slope_result_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
