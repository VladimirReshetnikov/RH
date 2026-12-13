import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionContract

/-! Read the retained product as a rational scalar before applying the filling matrix. -/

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

def retainedScalar := fstT (a.maskedRetained (succ P) b l)

theorem retained_scalar_embed :
    (embed (inst2 (a.retainedScalar P b l) v (var 0)) ≐
      inst2 (a.maskedRetained (succ P) b l) v (var 0)) ∈ theory M x := by
  have e : inst2 (a.retainedScalar P b l) v (var 0) =
      fstT (inst2 (a.maskedRetained (succ P) b l) v (var 0)) := by
    simp only [retainedScalar,inst2,subst_fstT]
  rw [e]
  by_cases good : a.fullFits v ∈ theory M x
  · have ctx := prepend (a.masked_retained_good (succ P) b l v good)
      (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (scalar_roundtrip_of_eq (item ctx 0))
  · have ctx := prepend (a.masked_retained_bad (succ P) b l v good)
      (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (scalar_roundtrip_of_eq ((item ctx 0).eqTrans embed_zero.eqSymm))

include g hp ok hl

theorem retained_scalar_agrees (hv : lt v a.fullWords ∈ theory M x) :
    agreesAt a.p (succ (succ P)) (inst2 (a.retainedScalar P b l) v (var 0))
      (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
        v (var 0)) ∈ theory M x := by
  have ctx := prepend (a.retained_scalar_embed P b l v (M := M) (x := x))
    (prepend (a.retained_schur_agrees g hp ok P b l v hl hv) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (agrees_of_q_embed
    (q_agree_congr (item ctx 0).eqSymm (.eqRefl _) (item ctx 1)))

#print axioms retained_scalar_embed
#print axioms retained_scalar_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
