import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleRationalEstimate

/-! A series coefficient may use the actual outer expansion or any
reselection of its high digits. The realizing lists may depend on
each internal jet index, with no uniform choice of a list program. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
open TerminalJetDivisibility (degreeExponent homogeneous factorialTerms)
open TerminalJetExponential (rationalJet homogeneous_rational_jet)
open RationalDeterminantPrimeIntegral (integral integralTerms subst_integral)
open RationalNormalForm (denominator_positive)
open SpreadCodedPAdicIntegrality (sDivisible)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)

def replayedCoefficient (Ω : Set (Fm PTm 1)) (H t : PTm 1) : Prop :=
  ∃ L X T : PTm 1,
    outerExpansionRealized Ω a.p a.degree a.S (succ H) a.m a.J a.N a.directions a.marks a.counts
      a.forward a.inverse a.edges a.r a.Q D I L X T ∧
    ((t ≐ expansionSum a.p (pw a.p a.J) D L X T) ∈ Ω ∨
     ∃ R : PTm 1, (t ≐ expansionSum a.p (pw a.p a.J) D L
       (reselect (pw a.p (succ (succ H))) L X R T) T) ∈ Ω)

private theorem of_equal {s t : PTm 1} (eq : (s ≐ t) ∈ theory M x)
    (ht : integral a.p t ∈ theory M x) : integral a.p s ∈ theory M x := by
  have use := prepend eq (prepend ht (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) use
  have h : [s ≐ t,integral a.p t] ⊢[PRAAx] s ≐ t := item use 0
  ipra_rw [h] using [subst_integral]
  exact item use 1

include g hp hI hs perm lim

theorem replayed_integral (H t : PTm 1)
    (row : a.replayedCoefficient D I (theory M x) H t) : integral a.p t ∈ theory M x := by
  obtain ⟨L,X,T,rows,eq⟩ := row
  have ctx := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have pos := close (maximal M x) ctx (a.positive (item ctx 0))
  have agree := replayed_expansion g a.p a.degree a.S H a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r a.Q D I C L X T
  rcases eq with raw | ⟨R,edited⟩
  · exact a.of_equal raw (agree zero hp pos hI hs perm lim rows).1
  exact a.of_equal edited (agree R hp pos hI hs perm lim rows).2.1

theorem replayed_terms (H : PTm 1) (G : PTm 2) (m y : PTm 1)
    (rows : ∀ i : PTm 1, lt i m ∈ theory M x →
      a.replayedCoefficient D I (theory M x) H (inst2 G i y)) :
    integralTerms G a.p y m ∈ theory M x := by
  unfold integralTerms
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_integral,subst_inst2,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro i hi
  exact a.replayed_integral g hp D I C hI hs perm lim H _ (rows i hi)

#print axioms replayed_integral
#print axioms replayed_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
