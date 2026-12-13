import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionVisible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCongruenceMultiply

/-! Read a single coordinate of a straightened site as the residue of the weighted natural sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFubini (rowBody row_entry rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct subst_rowProduct)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral qDivisible_congr)
open RationalGaussianRealPart (embedBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H s v t : PTm 1)

def siteParameters :=
  let f := a.family s
  let W := replayTable a.p a.degree a.S H a.m a.J a.directions a.marks a.counts
    a.forward a.inverse a.edges a.N a.r s
  transportData a.p a.degree a.S H W (a.localWeights H s (digit a.fullBase v s))
    f.diagram f.marking f.fibres f.count f.size

def siteTerms := pairT (a.siteParameters H s v) (digit a.degree t s)

def siteTotal :=
  ap2 (sumF (coordinateBody rowProductWeight transportBody)) (a.family s).size
    (a.siteTerms H s v t)

theorem site_total_at (hd : Γ ⊢[PRAAx] lt (digit a.degree t s) a.degree) :
    Γ ⊢[PRAAx] entry (a.expansionAt H s (digit a.fullBase v s)) (digit a.degree t s) ≐
      rem (a.siteTotal H s v t) (pw a.p (succ H)) :=
  weighted_vector_at _ _ _ _ _ _ _ hd

theorem site_coordinate_at (i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (coordinateBody rowProductWeight transportBody) i (a.siteTerms H s v t) ≐
      entry (a.localWeights H s (digit a.fullBase v s)) i *
        entry (inst3 (a.replayFactors H) s i (var 0)) (digit a.degree t s) := by
  simp only [replay_factor_at,slot_inst]
  refine (coordinate_body_at _ _ _ _ _).eqTrans ?_
  exact congrMul (transport_weight _ _ _ _ _ _ _ _ _ _ _ _)
    (entry_congr (transport_body _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _))

#print axioms site_total_at
#print axioms site_coordinate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
