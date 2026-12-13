import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionModel

/-! The signed sum for one site agrees with the unreduced natural sum at any basis coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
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

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H v t : PTm 1) (fit : a.fullFits v ∈ theory M x)

include g hp fit

theorem site_sum_agrees (s : PTm 1) (hs : lt s a.Q ∈ theory M x) :
    qAgrees a.p (succ H) (visibleNat (a.siteTotal H s v t))
      (GaussianRationalFubini.row (a.markedCell H) s a.base (pairT v (pairT t (var 0)))) ∈
      theory M x := by
  let A := embedBody (natCode (coordinateBody rowProductWeight transportBody))
  let B := rowBody (a.markedCell H)
  let z := pairT s (pairT v (pairT t (var 0 : PTm 1)))
  let L := (a.family s).size
  have data := prepend hp (prepend hs (prepend fit (by simp [Uses] : Uses (theory M x) [])))
  have hv := retained_digit a.Q a.fullBase a.records v s (item data 2) (item data 1)
  have sum := sum_in_model g A B a.p (succ H) L (a.siteTerms H s v t) z hp (by
    intro j hj
    have ctx := prepend hj data
    exact close (maximal M x) ctx (a.projected_term_agrees H s v t j (item ctx 1) hv.wk (item ctx 0)))
  have ctx := prepend sum data
  apply close (maximal M x) ctx
  have short := projected_row_short a.records a.fullBase (a.markedSamples H) s v t
    (var 0 : PTm 1) a.base (by simp only [slot_inst]; exact hv)
    (by simp only [slot_inst]; exact le_of_lt (tuple_base_at _ _ _ (item data 1)))
  rw [slot_inst] at short
  exact q_agree_congr (visible_sum _ _ _).eqSymm short.wk.eqSymm (item ctx 0)

#print axioms site_sum_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
