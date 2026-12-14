import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEndomorphismFactor
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # A binomial relation with an arbitrary scalar multiplier

Write X^D = p u at precision q, for any u and p dividing q.
Reducing the scalar before constructing the relation keeps it in
range and preserves the vanishing needed by the projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

def weightedRoot (q p u : PTm n) := rootOf q (rem (p*u) q)
ipra_subst weightedRoot [subst_rootOf,rem]

theorem weighted_root_lt (q p D u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (weightedRoot q p u) (pw q D) :=
  relation_lt _ _ _ hq hD

theorem weighted_root_low (q p I u : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] lowZero p q I (weightedRoot q p u) := by
  have pos := Common.pos_of_one_le hp
  have mul := dvd_mul' pos u (dvd_self' pos)
  refine low_binomial _ _ _ _ hp hq div ?_ (le_of_lt (rem_lt _ _ hq))
  exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hq) (eq_of_dvd' pos div)).eqTrans mul

theorem weighted_root_power (q p D S u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    Γ ⊢[PRAAx] generatorPower q D R S D ≐
      scalarVector q D p (scalarVector q D u (unit (monicPacket q D R S))) := by
  have pos := le_trans Common.one_le_two hq
  refine (MonicBasis.binomial_root q D S (rem (p*u) q) hq hD (rem_lt _ _ pos)).eqTrans ?_
  exact (coeff_scale_rem _ _ _ _ pos).eqSymm.eqTrans (scale_mul _ _ _ _ _ pos).eqSymm

#print axioms weighted_root_lt
#print axioms weighted_root_low
#print axioms weighted_root_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
