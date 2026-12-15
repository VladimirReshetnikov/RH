import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical

/-! Read the real integer coefficients of either filling as natural
residues. Negative entries use the same sign convention as the pivot weights. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (reverse_agreement nat_integral multiply_natural
  residue subst_residue remove_denominator cleared subst_cleared cleared_agreement)

theorem filling_residue (p k F r d e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let v := fstT (coefficient F r d e)
    Γ ⊢[PRAAx] agreesAt p k v (natCode (residue (pw p k) v)) := by
  intro v
  have eq : Γ ⊢[PRAAx] v ≐ integerCode (numeratorOf v) :=
    (congrFst (filling_coefficient_code F (succ d) r e)).eqTrans ((fst_pair _ _).eqTrans
      (normalized_integer _))
  exact reverse_agreement hp (agree_congr (.eqRefl _) eq.eqSymm (basis_agreement p k (fstT v) hp))

#print axioms filling_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
