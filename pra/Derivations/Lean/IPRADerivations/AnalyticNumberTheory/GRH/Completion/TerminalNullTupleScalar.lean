import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandScalarModel

/-! The product of the selected entries is one for equal words and zero as soon as one digit is strictly smaller. There is no restriction on any of the other digits in the latter case. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

variable (p F S H m J c U Y K A B E N r Q : PTm 1)
    (hp : prime p ∈ theory M x) (fit : le (pw p J * pw (pw p c) Q) F ∈ theory M x)
variable (P T D w v : PTm 1)
    (sites : ∀ s : PTm 1, lt s Q ∈ theory M x →
      tupleSite (theory M x) p F S H m J c U Y K A B E N r P T s (digit D w s) (digit D v s))

include hp fit sites

theorem tuple_scalar_same (g : Generated M x) (eq : (w ≐ v) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ one) ∈ theory M x := by
  apply band_scalar_one_mem g
  intro s hs
  have use := prepend eq (by simp [Uses] : Uses (theory M x) [])
  have e : [w ≐ v] ⊢[PRAAx] digit D w s ≐ digit D v s := by
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl D,item use 0,.eqRefl s]
  have early := close (maximal M x) use (le_congr e.eqSymm (.eqRefl _) (le_refl _))
  have read := tuple_site_delta p F S H m J c U Y K A B E N r Q hp fit P T s _ _ hs (sites s hs) early
  have ctx := prepend read use
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (eqb_of_eq e.wk))

theorem tuple_scalar_gap (s : PTm 1) (hs : lt s Q ∈ theory M x)
    (gap : lt (digit D w s) (digit D v s) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ zero) ∈ theory M x := by
  have use := prepend gap (by simp [Uses] : Uses (theory M x) [])
  have early := close (maximal M x) use (le_of_lt (item use 0))
  have read := tuple_site_delta p F S H m J c U Y K A B E N r Q hp fit P T s _ _ hs (sites s hs) early
  have ctx := prepend read use
  exact band_scalar_zero_mem _ _ _ _ _ _
    ⟨s,hs,close (maximal M x) ctx ((item ctx 0).eqTrans (eqb_of_ne (Common.ne_of_lt (item ctx 1))))⟩

#print axioms tuple_scalar_same
#print axioms tuple_scalar_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
