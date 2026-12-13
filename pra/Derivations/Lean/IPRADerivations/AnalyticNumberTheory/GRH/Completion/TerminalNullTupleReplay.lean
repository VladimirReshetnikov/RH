import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSeries

/-! The tuple and precision arguments meet at one coefficient comparison.
The target multiplier clears the derivative row. The factorial loss uses
the number of direction variables of the jet, independent of the length
of the expansion of each one of its series coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

def replayedJet (Ω : Set (Fm PTm 1)) (H d cost W z : PTm 1) : Prop :=
  ∃ (A G : PTm 2) (Q : ZB) (N b L m y : PTm 1),
    le d b ∈ Ω ∧ le (inst1 N y*L) cost ∈ Ω ∧
    lt b (pw a.p L) ∈ Ω ∧ homogeneous A Q N b m y ∈ Ω ∧
    (∀ i : PTm 1, lt i m ∈ Ω → a.replayedCoefficient D I Ω H (inst2 G i y)) ∧
    matchesJet a.p H W z (rationalJet (factorialTerms A N) G Q m y) ∈ Ω

include g hp hI hs perm lim

theorem of_replayed_jet (q d cost w z : PTm 1) (hq : nonzero q ∈ theory M x)
    (live : (rem z (pw a.p (succ (val a.p (scaledTarget a.p a.J D I d w a.cost q)))) ≐ zero) ∉ theory M x)
    (jet : a.replayedJet D I (theory M x) (val a.p (scaledTarget a.p a.J D I d w a.cost q))
      d cost (denominatorOf q) z) :
    clearedEstimate a.p a.J D I C d cost w a.fees q ∈ theory M x := by
  obtain ⟨A,G,Q,N,b,L,m,y,hd,hc,small,hom,rows,eq⟩ := jet
  exact a.of_rational_jet hp D I C d w hs perm lim q cost z hq live A G Q N b L m y hd hc small hom
    (a.replayed_terms g hp D I C hI hs perm lim _ G m y rows) eq

variable (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include hb ok hi fits hq

theorem schur_replayed_estimate (d w : PTm 1) :
    let u := a.shift D I d w
    let H := rowOrder a.p u R i
    let Z := a.schurSum H b (a.weights H u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, a.replayedJet D I (theory M x) H d cost (denominatorOf (entry R i)) (entry Z l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro u H Z
  obtain ⟨l,hl,live⟩ := a.schur_detect g hp ok b hb R i hi fits hq u
  exact ⟨l,hl,live,fun cost => a.of_replayed_jet g hp D I C hI hs perm lim _ d cost w _ hq live⟩

#print axioms of_replayed_jet
#print axioms schur_replayed_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
