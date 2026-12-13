import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedSparse

/-! A support test on the original variables, together with the
bounded direction indices, suffices for replay of the entire series. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def sparseDirection (P D I X c F b z w : PTm 1) :=
  supportBudget a.p (pw a.p a.J) D I
    (indexedGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w D I)
    (indexedPairing a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w)
    (entry a.edges (entry F b)) X (a.Q*c) z

theorem sparse_direction_series (g : Generated M x) (D I W N X c F J B m k r H P T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      a.sparseDirection P D I X c F b z (tableItem T b z) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  refine a.local_direction_series g D I W N X c F J B m k r H P T hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,test⟩ := data b z spot
  refine ⟨ad,?_⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend perm (prepend hf (prepend hx
    (prepend h0 (prepend spot (prepend test nil))))))
  have s := item ctx 5
  exact close (maximal M x) ctx (support_budget a.p (pw a.p a.J) D I _ _ N X a.Q c a.edges a.forward
    a.inverse a.r F m b z (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
      s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₂ (item ctx 6))

#print axioms sparse_direction_series

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
