import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDual

/-! Select occupied digits and their predecessors at a fixed Kronecker radix. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  scalarVector subst_scalarVector scalar_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries product_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitAt (d N a i : PTm n) := entry (degreeCounts (succ d) a N) i
ipra_subst digitAt [subst_entry,subst_degreeCounts]

def active (d N a i : PTm n) := monus one (eqb (digitAt d N a i) zero)
ipra_subst active [subst_eqb,subst_digitAt]

def lower (d a i : PTm n) := monus a (pw (succ d) i)
ipra_subst lower

def previous (d N a i : PTm n) := active d N a i * multiplicity d N (lower d a i)
ipra_subst previous [subst_active,subst_multiplicity,subst_lower]

theorem digit_bound (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a k)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (digitAt d N a i) k :=
  le_congr (.eqRefl _) w.andE₂ (coordinate_bound _ _ _ hi)

#print axioms digit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
