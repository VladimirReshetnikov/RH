import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScaledSlopeResult
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerGcdProduct

/-! # A size condition for an arbitrary multiplier

Replace t by its gcd with the packet modulus before comparing slopes.
The original multiplier may have a large prime-to-p part. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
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
open PrimePowerCancellation (gcd_product_reserve)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_dvd' dvd_le' dvd_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_scale_gcd {q D t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B) :
    Γ ⊢[PRAAx] scalarVector q D (gcd t q) A ≐ scalarVector q D (gcd t q) B := by
  let z := solve q t (gcd t q)
  have div := dvd_self' (gcd_pos (B := q) (Common.pos_of_one_le ht))
  have sol := (congrAp2 remF (mul_comm z t) (.eqRefl q)).eqTrans
    (solve_of_divisible q t _ hq ht div)
  have act (H : PTm n) := (scalar_vector_multiply q D z t H hq).eqTrans
    (scalar_residue_congr _ _ _ _ _ hq sol)
  exact (act A).eqSymm.eqTrans ((scalar_right_congr _ _ _ eq).eqTrans (act B))

theorem slope_result_small (p d D I R S U V j B E A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hj : Γ ⊢[PRAAx] le two j) (hd : Γ ⊢[PRAAx] le j d)
    (red : Γ ⊢[PRAAx] scalarVector (pw p (d+d)) D one B ≐ B)
    (ht : Γ ⊢[PRAAx] le one t)
    (small : Γ ⊢[PRAAx] lt (inst2 derivativeWeight j p*p*t) (pw p (d+d)))
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] scalarVector q D t (scalarVector q D (inst2 derivativeWeight j p)
        (monicMul q D R S (generatorPower q D R S (p+one)) A)) ≐ scalarVector q D t B)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    Γ ⊢[PRAAx] slopeResult (pw p (d+d)) p D I R S V j B E := by
  let q := pw p (d+d)
  let c := inst2 derivativeWeight j p
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have hc := Common.one_le_mul _ _ (derivative_weight_pos p j hp hj)
    (le_trans Common.one_le_two hp.andE₁)
  have pt := Common.pos_of_one_le ht
  have pg := gcd_pos (B := q) pt
  have low := dvd_le' pg (gcd_dvd' (b := q) pt).andE₁ pt
  have reserve := gcd_product_reserve _ _ _ _ hp hc ht small
  refine slope_result_scaled _ _ _ _ _ _ _ _ _ _ _ A (gcd t q) hp wide packet hj hd red
    (Common.one_le_of_pos pg) reserve ?_ (packet_scale_gcd hq ht eq) read
  exact lt_congr ((mul_comm _ _).eqTrans (mul_assoc _ _ _).eqSymm) (.eqRefl _) (lt_of_le_of_lt (mul_le_mul_left (c*p) low) small)

#print axioms packet_scale_gcd
#print axioms slope_result_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
