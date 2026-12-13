import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSelection

/-! Transport the computed power tables to the exponential comparison.
Only one specified occurrence in each power has to supply a charge.
The other occurrences have already been absorbed into the integral weight. -/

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
open RationalDeterminantPrimeIntegral (integral)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def powerRows (D I : PTm 1) (Ω : Set (Fm PTm 1)) (H V T : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i T ∈ Ω →
    let v := entry V i
    integral a.p (powerScalar v) ∈ Ω ∧
    ∀ j : PTm 1, lt j (powerLength v) ∈ Ω →
      outerFactorRealized Ω a.p a.degree a.S (succ H) a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r a.Q D I
        (picked a.p (powerIndices v) (powerGrades v) j)
        (picked a.p (powerIndices v) (powerValues v) j)

theorem selected_replay (D I H V T : PTm 1) (hp : prime a.p ∈ theory M x)
    (data : a.powerRows D I (theory M x) H V T) :
    let W := pw a.p a.J
    outerExpansionRealized (theory M x) a.p a.degree a.S (succ H) a.m a.J a.N a.directions
      a.marks a.counts a.forward a.inverse a.edges a.r a.Q D I (gradeTable a.p V T)
      (selectedTable a.p W D V T) T := by
  intro W i hi
  obtain ⟨int,factors⟩ := data i hi
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hi (prepend int nil))
  refine ⟨close (maximal M x) ctx (picked_integral a.p W D V T i (item ctx 0) (item ctx 1)
    (item ctx 2)),?_⟩
  intro j hj
  have use := prepend hi (prepend hj nil)
  have len := grade_table_length a.p V T i (item use 0)
  have hit := close (maximal M x) use (lt_congr (.eqRefl j) len (item use 1))
  obtain ⟨s,e,h,C,k,b,l,hs,he,hh,deg,hk,hl,grade,coord⟩ := factors j hit
  have u := prepend hi (prepend hit (prepend grade (prepend coord nil)))
  exact ⟨s,e,h,C,k,b,l,hs,he,hh,deg,hk,hl,
    close (maximal M x) u ((picked_grade a.p V T i j (item u 0) (item u 1)).eqTrans (item u 2)),
    close (maximal M x) u ((picked_value a.p W D V T i j (item u 0) (item u 1)).eqTrans (item u 3))⟩

#print axioms selected_replay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
