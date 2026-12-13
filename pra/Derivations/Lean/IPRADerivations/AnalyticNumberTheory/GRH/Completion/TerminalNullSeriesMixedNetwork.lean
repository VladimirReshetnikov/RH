import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedRouted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedBudget

/-! Replay the charged direction using one extracted p factor. The
remaining divisibility test contains only the on-lattice columns. -/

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

def oneDirection (P D I F b w : PTm 1) :=
  oneBudget a.p (pw a.p a.J) D I
    (indexedGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w D I)
    (indexedPairing a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks
      a.counts a.forward a.inverse a.edges a.r (entry F b) w)

theorem mixed_direction_series (g : Generated M x) (D I W N X c F J B m k r H P T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      a.oneDirection P D I F b (tableItem T b z) ∈ theory M x ∧
      routedColumns a.p N X a.Q c a.edges a.forward F b z ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  refine a.local_direction_series g D I W N X c F J B m k r H P T hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,budget,pure⟩ := data b z spot
  refine ⟨ad,?_⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend perm (prepend hf (prepend hx
    (prepend spot (prepend budget (prepend pure nil))))))
  have h := (item ctx 4).andE₁
  have h' := (item ctx 4).andE₂.andE₁
  have form := gamma_item_well_formed a.p N X a.Q c a.edges a.forward F m b z h h'
  have div := chosen_clears a.p N X a.Q c a.edges a.forward a.inverse a.r F m b z
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) h h' (item ctx 6)
  exact close (maximal M x) ctx (budget_of_clears a.p (pw a.p a.J) D I _ _ _ (item ctx 0)
    form (item ctx 4).andE₂.andE₂.andE₂ div (item ctx 5))

#print axioms mixed_direction_series

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
