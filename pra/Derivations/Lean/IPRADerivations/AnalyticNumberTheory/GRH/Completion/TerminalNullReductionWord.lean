import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionRows

/-! Multiply the site congruences along a fixed coordinate word. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (H v t : PTm 1) (fit : a.fullFits v ∈ theory M x)

include g hp ok fit

theorem word_weight_agrees :
    qAgrees a.p (succ H) (visibleNat (wordWeight a.degree (a.retainedRows H v) a.Q t))
      (rowProduct (a.markedCell H) a.base a.Q (pairT v (pairT t (var 0)))) ∈ theory M x := by
  let y := pairT a.degree (pairT (a.retainedRows H v) t)
  let z := pairT a.base (pairT v (pairT t (var 0 : PTm 1)))
  have terms := product_in_model g (visibleNat wordWeightBody) (rowSumBody (a.markedCell H))
      a.p (succ H) a.Q y z hp (by
    intro s hs
    have ctx := prepend (a.site_digit_agrees g hp ok H v t fit s hs)
      (prepend hs (by simp [Uses] : Uses (theory M x) []))
    apply close (maximal M x) ctx
    simp only [inst2,subst_visibleNat]
    have h := (word_weight_at a.degree (a.retainedRows H v) t s).eqTrans
      (entry_congr (a.retained_rows_at H v s (item ctx 1)) (.eqRefl _))
    exact q_agree_congr (visible_congr h.eqSymm) (row_sum_at _ _ _ _).eqSymm (item ctx 0)) (by
    intro s _
    have ctx := prepend hp (by simp [Uses] : Uses (theory M x) [])
    apply close (maximal M x) ctx
    simp only [inst2,subst_visibleNat]
    exact visible_integral _ _ (item ctx 0))
  have ctx := prepend terms (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (q_agree_congr (visible_product _ _ _).eqSymm
    (.eqRefl _) (item ctx 0))

#print axioms word_weight_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
