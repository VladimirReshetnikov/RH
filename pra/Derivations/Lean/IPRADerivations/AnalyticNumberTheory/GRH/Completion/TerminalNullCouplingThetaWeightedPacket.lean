import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedAction
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # Signed lifts with scalar inverse data in the inert case

The binomial relation X^D = −p j is chosen from the residue lift b
and its inverse j modulo q. The construction works at every precision
divisible by p and needs no lifting hypotheses on the action series. -/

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
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open MonicProjection (low_binomial lowZero)
open ModularArithmetic (base_divides_power)
open BinomialReduction (relation_lt)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionScalar (q D R S x : PTm n) := scalarVector q D x (unit (monicPacket q D R S))
ipra_subst actionScalar [subst_scalarVector,subst_unit,subst_monicPacket]

theorem weighted_packet (q p D I S u V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (div : Γ ⊢[PRAAx] dvd p q)
    (lo : Γ ⊢[PRAAx] le one I) (hi : Γ ⊢[PRAAx] le I D) (dim : Γ ⊢[PRAAx] le two D)
    (inv : let R := weightedRoot q p u
      Γ ⊢[PRAAx] monicMul q D R S (actionScalar q D R S u) V ≐ unit (monicPacket q D R S)) :
    let R := weightedRoot q p u
    Γ ⊢[PRAAx] parameterPacket q p D I R S (actionScalar q D R S u) V := by
  have pos := le_trans Common.one_le_two hq
  refine .andI hp (.andI hq (.andI div (.andI lo (.andI hi (.andI dim ?_)))))
  exact .andI (weighted_root_lt _ _ _ _ pos (le_trans lo hi))
    (.andI (weighted_root_low _ _ _ _ (le_trans Common.one_le_two hp) pos div)
      (.andI (weighted_root_power _ _ _ _ _ hq dim) inv))

theorem inert_signed_action (q p D S j b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (div : Γ ⊢[PRAAx] dvd p q)
    (dim : Γ ⊢[PRAAx] le two D) (inv0 : Γ ⊢[PRAAx] rem (j*b) q ≐ one) :
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    Γ ⊢[PRAAx] signedAction q p D D R S (L u) (scalarVector q D (pred q) (L b)) (L p) (L j) (L b) := by
  intro u R L
  have pos := le_trans Common.one_le_two hq
  have hD := le_trans Common.one_le_two dim
  have hR := weighted_root_lt q p D u pos hD
  have inv := scalar_unit_inverse q D R S j b hq hD hR inv0
  have neg := coeff_opposite_units q D R S (L b) (L j) pos hD
    ((coeff_mul_comm _ _ _ _ _ _ pos hD).eqTrans inv)
  refine .andI (weighted_packet _ _ _ _ _ _ _ hp hq div hD (le_refl _) dim ?_) ?_
  · exact (mul_pair_congr _ _ _ _ (scale_mul _ _ _ _ _ pos).eqSymm (.eqRefl _)).eqTrans neg
  refine .andI dim (.andI (scalar_unit_fixed _ _ _ _ _ hq hD hR)
    (.andI (scalar_unit_fixed _ _ _ _ _ hq hD hR) (.andI inv ?_)))
  exact (sum_congr _ _ (.eqRefl _) (weighted_root_power q p D S u hq dim)).eqTrans
    (scalar_unit_opposite q D R S p j hq hD hR)

#print axioms weighted_packet
#print axioms inert_signed_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
