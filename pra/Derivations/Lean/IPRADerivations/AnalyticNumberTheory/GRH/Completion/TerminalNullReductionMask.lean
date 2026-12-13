import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedComparison

/-! Compare the actual masked coordinates with the projected Schur polynomial at every word. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open GaussianRationalFubini (column columnBody column_entry columnSumBody column_sum_at subst_column)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1) (fit : a.fullFits v ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x)

include g hp ok hl

theorem retained_schur_agrees (hv : lt v a.fullWords ∈ theory M x) :
    qAgrees a.p (succ (succ P)) (inst2 (a.maskedRetained (succ P) b l) v (var 0))
      (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
        v (var 0))) ∈ theory M x := by
  refine a.masked_agreement (succ P) b l v _ _ _ hp ?_
  intro good
  have read := a.projection_grid_read g P b l
  rw [gridRead,all_iff g] at read
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_embed,subst_inst2,subst_column,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at read
  have e : (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
      v (var 0)) ≐ column (a.projectionGrid P b l) v (pw a.degree a.Q) (var 0)) ∈ theory M x :=
    read v hv
  have ctx := prepend e (prepend (a.grid_column_agrees g hp ok P b l v good hl)
    (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (q_agree_congr (.eqRefl _) (item ctx 0).eqSymm (item ctx 1))

#print axioms retained_schur_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
