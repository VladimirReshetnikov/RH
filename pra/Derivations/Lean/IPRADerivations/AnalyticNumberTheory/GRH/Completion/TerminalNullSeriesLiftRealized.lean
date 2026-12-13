import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftRead

/-! For every site, edge, row and pair of directions, construct the
outer replay witness. Heights are indexed from one by h+1 and g+1. -/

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

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def liftedDirection (P s e h i g j l : PTm 1) :=
  pairingInput a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r s e h i g j l

def liftedGrade (D I s e h i g j b : PTm 1) :=
  pairingGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r s e h i g j b D I

theorem lifted_direction_realized (P D I s e h i g j b l : PTm 1)
    (hp : prime a.p ∈ theory M x) (hs : lt s a.Q ∈ theory M x) (he : lt e a.r ∈ theory M x)
    (hh : lt h a.N ∈ theory M x) (hi : lt i (succ h) ∈ theory M x)
    (hg : lt g a.N ∈ theory M x) (hj : lt j (succ g) ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x) :
    outerFactorRealized (theory M x) a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r a.Q D I
      (a.liftedGrade D I s e h i g j b) (a.liftedDirection P s e h i g j l) := by
  let q := pw a.p (entry a.edges e)
  let t := entry (entry a.forward e) s
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hh (prepend hi (prepend hg (prepend hl nil))))
  refine ⟨s,e,succ g,heightPoint a.N h i q,j,b,l,hs,he,hg,?_,hj,hl,?_,?_⟩
  · exact close (maximal M x) ctx (height_point_degree _ _ _ _ (item ctx 1) (item ctx 2))
  · exact close (maximal M x) ctx (height_point_grade a.p a.degree a.S a.m a.J a.N a.directions
      a.marks a.counts a.forward a.inverse a.edges a.r s t h i g j b D I q (item ctx 1) (item ctx 2)).eqSymm
  · exact close (maximal M x) ctx (replay_pairing_input a.p a.degree a.S (succ P) a.m a.J a.N a.directions
      a.marks a.counts a.forward a.inverse a.edges a.r s e h i g j l
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4))

#print axioms lifted_direction_realized

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
