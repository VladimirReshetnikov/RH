import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandModel

/-! Record which two local row numbers realize a site. In a generated model only their order at this site is needed to recover the triangular entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def tupleSite (Ω : Set (Fm PTm 1)) (p F S H m J c U Y K A B E N r P T s i j : PTm 1) : Prop :=
  let V := replayTable p F S H m J U Y K A B E N r s
  ∃ (f : Family 1),
    f.valid ∈ Ω ∧ le f.rank m ∈ Ω ∧ le (horizon f.shape) N ∈ Ω ∧
    f.fitsDigit p c ∈ Ω ∧ f.siteRectangle p F J c U s ∈ Ω ∧ lt i f.size ∈ Ω ∧ lt j f.size ∈ Ω ∧
    (entry P s ≐ entry f.pivots j) ∈ Ω ∧
    (entry T s ≐ transportTerm p F S H V f.diagram f.marking f.fibres f.count f.size i) ∈ Ω

theorem tuple_site_realized {Ω : Set (Fm PTm 1)} {p F S H m J c U Y K A B E N r P T s i j : PTm 1}
    (h : tupleSite Ω p F S H m J c U Y K A B E N r P T s i j) :
    siteRealized Ω p F S H m J c U Y K A B E N r P T s := by
  obtain ⟨f,fields⟩ := h
  exact ⟨f,i,j,fields⟩

variable {M : PRAModel} {x : M.V}
variable (p F S H m J c U Y K A B E N r Q : PTm 1)
    (hp : prime p ∈ theory M x) (fit : le (pw p J * pw (pw p c) Q) F ∈ theory M x)

include hp fit in
theorem tuple_site_delta (P T s i j : PTm 1) (hs : lt s Q ∈ theory M x)
    (data : tupleSite (theory M x) p F S H m J c U Y K A B E N r P T s i j)
    (early : le i j ∈ theory M x) :
    (entry (entry T s) (bandAddress p J c P s) ≐ eqb i j) ∈ theory M x := by
  obtain ⟨f,valid,hm,hN,room,rect,_,hj,pivot,row⟩ := data
  have fields := prepend hj (prepend early (prepend pivot (prepend row
    (by simp [Uses] : Uses (theory M x) []))))
  have size := prepend hs (prepend fit (prepend room (prepend rect fields)))
  have use := prepend hp (prepend valid (prepend hm (prepend hN size)))
  apply close (maximal M x) use
  have read := f.site_transport_pivot p F S H m J c U Y K A B E N r Q s
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4) (item use 5)
    (item use 6) (item use 7) i j (item use 8) (item use 9)
  exact (entry_congr (item use 11) (congrMul (.eqRefl _) (item use 10))).eqTrans read

#print axioms tuple_site_realized
#print axioms tuple_site_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
