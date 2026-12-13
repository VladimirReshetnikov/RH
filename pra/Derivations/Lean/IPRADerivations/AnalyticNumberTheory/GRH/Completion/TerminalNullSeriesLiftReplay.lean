import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftGrids

/-! Bounded indices suffice to realize both grid entries at their
actual edge. The partner site is never supplied independently. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (coefficients scales)
open RationalDeterminantPrimeIntegral (integral)

open TerminalFillingKronecker (labelRange)

open private label_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem grid_realized (P D I F T m N b z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hb : lt b m ∈ theory M x) (hz : lt z (succ N) ∈ theory M x)
    (ad : indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x) :
    outerFactorRealized (theory M x) a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r a.Q D I
      (tableItem (a.gradeGrid D I F T m N) b z)
      (tableItem (a.pairingGrid P F T m N) b z) := by
  let w := tableItem T b z
  have nil : Uses (theory M x) [] := by simp [Uses]
  have bounds := prepend hf (prepend hb (prepend hz nil))
  have he := close (maximal M x) bounds (label_at F m a.r b (item bounds 0) (item bounds 1))
  have src := a.lifted_direction_realized P D I (dirSite w) (entry F b) (dirHeight w) (dirIndex w)
    (partnerHeight w) (partnerIndex w) (dirRow w) (dirCoordinate w)
    hp ad.1 he ad.2.1 ad.2.2.1 ad.2.2.2.1 ad.2.2.2.2.1 ad.2.2.2.2.2
  obtain ⟨s,e,g,C,j,d,l,hs,hf,hg,deg,hj,hl,grade,coord⟩ := src
  have use := prepend grade (prepend coord (prepend hb (prepend hz nil)))
  exact ⟨s,e,g,C,j,d,l,hs,hf,hg,deg,hj,hl,
    close (maximal M x) use ((a.grade_grid_at D I F T m N b z (item use 2) (item use 3)).eqTrans (item use 0)),
    close (maximal M x) use ((a.pairing_grid_at P F T m N b z (item use 2) (item use 3)).eqTrans (item use 1))⟩

#print axioms grid_realized

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
