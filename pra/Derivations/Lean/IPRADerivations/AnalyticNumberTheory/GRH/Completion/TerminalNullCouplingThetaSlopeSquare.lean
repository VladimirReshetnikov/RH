import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScaledSlopeResult
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerReserve

/-! # Losing two factors of p in the logarithmic comparison

For j ≥ 4 in odd characteristic, both the required gcd bound and
the strict comparison with the full precision follow from j ≤ d. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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
open PrimePowerCancellation (index_power_lt gcd_mul_power_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_result_square (p d D I R S U V j B E A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le (succ (succ two)) j)
    (hd : Γ ⊢[PRAAx] le j d)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] scalarVector q D (pw p two) (scalarVector q D (inst2 derivativeWeight j p)
        (monicMul q D R S (generatorPower q D R S (p+one)) A)) ≐ scalarVector q D (pw p two) B)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    Γ ⊢[PRAAx] slopeResult (pw p (d+d)) p D I R S V j B E := by
  have hj₂ : Γ ⊢[PRAAx] le two j := by ipra_le! with [hj]
  have hd₂ : Γ ⊢[PRAAx] le two (d+d) := by ipra_le! with [hj₂,hd]
  have split := eq_add_of_le hd₂
  have pos := le_trans Common.one_le_two hp.andE₁
  have weight := derivative_weight_mul p j hj₂
  refine slope_result_scaled _ _ _ _ _ _ _ _ _ _ _ A (pw p two) hp wide packet hj₂ hd red
    (pw_one_le pos two) ?_ ?_ eq read
  · have hc := Common.one_le_mul _ _ (derivative_weight_pos p j hp hj₂) pos
    refine gcd_mul_power_dvd p (monus (d+d) two) two _ _ hp hc ?_
      (congrAp2 powF (split.eqTrans (add_comm _ _)) (.eqRefl p))
    refine lt_congr weight.eqSymm (.eqRefl _) (index_power_lt p j j _ h₃ hj ?_)
    ipra_le! with [eq_add_of_le hj₂,split,hd]
  · refine lt_congr ?_ (.eqRefl _) (index_power_lt p j (j+two) (d+d) h₃ hj ?_)
    · refine (congrMul (.eqRefl _) (pw_add p j two)).eqTrans ?_
      refine Prf.eqTrans ?_ ((congrMul weight.eqSymm (.eqRefl (pw p two))).eqTrans ?_)
      · ipra_ring
      · ipra_ring
    · ipra_le! with [eq_add_of_le hj₂,hd]

#print axioms slope_result_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
