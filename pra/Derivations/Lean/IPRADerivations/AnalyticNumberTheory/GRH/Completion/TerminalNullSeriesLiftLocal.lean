import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftWeighted

/-! Apply the linear test directly to the two directions selected
on the original routed edge. No reference to any derived table occurs
in the local hypotheses. -/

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

def localBudget (P D I N X c F m b z w : PTm 1) :=
  weightedBudget a.p (pw a.p a.J) D I
    (indexedGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w D I)
    (indexedPairing a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w)
    (tableItem (a.networkGamma N X c F m) b z)

theorem local_direction_series (g : Generated M x) (D I W N X c F J B m k r H P T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      a.localBudget P D I N X c F m b z (tableItem T b z) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  refine a.budget_direction_series g D I W N X c F J B m k r H P T hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,fit⟩ := data b z spot
  refine ⟨ad,?_⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend fit (prepend spot nil)
  have h := (item ctx 1).andE₁
  have h' := (item ctx 1).andE₂.andE₁
  apply close (maximal M x) ctx
  apply weighted_budget_fits
  ipra_rw [a.grade_grid_at D I F T m N b z h h',a.pairing_grid_at P F T m N b z h h']
    using [subst_weightedBudget]
  exact item ctx 0

#print axioms local_direction_series

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
