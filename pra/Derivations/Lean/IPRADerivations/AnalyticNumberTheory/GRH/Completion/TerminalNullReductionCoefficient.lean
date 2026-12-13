import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionEntry

/-! Compute the projected coefficient by a single rational sum over the masked retained products. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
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
open RationalGaussianRealPart (embed_congr)
open RationalGaussianEmbedding (embed_zero scalarZero)
open RationalArithmetic (recode recode_guard multiply subst_multiply)
open RationalNormalForm (normalize_fixed_point)
open RationalAlgebra (multiply_add multiply_negative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open SpreadCodedPAdicIntegrality (sDivisible_congr sDivisible_multiply sDivisible_congr_exp)
open RationalSupMetric (denominatorOf)
open RationalFiniteFubini (column)
open GaussianRationalFubini (columnBody column_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1) (fit : a.fullFits v ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x)

def retainedCoefficient (A : PTm 2) (s d j : PTm 1) :=
  column (TerminalJetChain.first (a.retainedScalar P b l) (fillingMatrix A s d))
    j a.fullWords (var 0 : PTm 1)

include g hp ok hl

theorem retained_coefficient_agrees (A : PTm 2) (s d j : PTm 1) :
    agreesAt a.p (succ (succ P)) (a.retainedCoefficient P b l A s d j)
      (fstT (a.projectedCoefficient P b l (fillingMatrix A s d) j)) ∈ theory M x := by
  let L := a.retainedScalar P b l
  let R := a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0)
  have h : Fm.all (lt (var 0) (Syn.shift a.fullWords) ⟶
      agreesAt (Syn.shift a.p) (Syn.shift (succ (succ P)))
        (inst2 L (var 0) (Syn.shift (var 0))) (inst2 R (var 0) (Syn.shift (var 0)))) ∈
      theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_agreesAt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact fun i hi => a.retained_scalar_agrees g hp ok P b l i hl hi
  have e := a.projected_coefficient_at g P b l (fillingMatrix A s d) j
  unfold changeWeights at e
  rw [column_action_at,slot_inst] at e
  have ctx := prepend hp (prepend h (prepend e (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  refine agree_congr (.eqRefl _) ?_ (agree_filling_column L R A s d a.p _ a.fullWords j
    (var 0) (item ctx 0) (item ctx 1))
  exact ((congrFst (item ctx 2)).eqSymm.eqTrans ((fst_pair _ _).eqTrans
    (normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)))).eqSymm

#print axioms retained_coefficient_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
