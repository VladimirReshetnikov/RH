import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionProjected

/-! Reduce the weighted comparison to the real parts of the computed projected coefficients in a generated model. -/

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
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
open RationalIntegerNormalization (normalize)
open RationalSupMetric (rowDenominator)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem projected_real (g : Generated M x) (H b l : PTm 1) (K : PTm 3) (j : PTm 1) :
    (inst2 (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift H b l) (var 0))
      j (var 0) ≐ fstT (a.projectedCoefficient H b l K j)) ∈ theory M x := by
  have ctx := prepend (a.projected_coefficient_at g H b l K j) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  refine Prf.eqTrans ?_ (congrFst (item ctx 0))
  unfold changeWeights
  rw [column_action_at,slot_inst]
  exact (RationalNormalForm.normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)).eqSymm.eqTrans
    (fst_pair _ _).eqSymm

def weightedAccuracy (Ω : Set (Fm PTm 1)) (H P b l S V r : PTm 1) (K Z : PTm 3)
    (F : PTm 2) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ H)
      (multiply (multiply (normalize (ZT.ofNat c) one) (fstT (a.projectedCoefficient P b l K j)))
        (inst2 F j (var 0)))
      (multiply (inst2 F j (var 0))
        (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q b S V r) Z)
          j (slotTerms b S V r) (var 0))) ∈ Ω

theorem weight_errors (g : Generated M x) (H P b l S V r : PTm 1) (K Z : PTm 3)
    (F : PTm 2) (J c : PTm 1)
    (h : a.weightedAccuracy (theory M x) H P b l S V r K Z F J c) :
    closeColumns (slotPolynomial a.Q b S V r) F Z
      (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift P b l) (var 0))
      (slotTerms b S V r) J (var 0) (normalize (ZT.ofNat c) one) a.p (succ H) ∈ theory M x := by
  rw [closeColumns,all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_agreesAt,subst_inst2,subst_multiply,
    RationalFiniteFubini.subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j hj
  have ctx := prepend (a.projected_real g P b l K j)
    (prepend (h j hj) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (agree_congr
    (multiply_congr (multiply_congr (.eqRefl _) (item ctx 0).eqSymm) (.eqRefl _))
    (.eqRefl _) (item ctx 1))

#print axioms projected_real
#print axioms weight_errors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
