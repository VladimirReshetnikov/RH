import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftCharges

/-! To obtain the full powered expansion it is enough to find a pair
of directions for each active gamma coefficient. The two natural
valuation inequalities cover the pairing and the excess grade. -/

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

theorem budget_direction_series (g : Generated M x) (D I W N X c F J B m k r H P T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      budgetFits a.p (pw a.p a.J) D I (tableItem (a.gradeGrid D I F T m N) b z)
        (tableItem (a.pairingGrid P F T m N) b z) (tableItem (a.networkGamma N X c F m) b z) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  let A := a.networkGamma N X c F m
  let G := a.gradeGrid D I F T m N
  let Z := a.pairingGrid P F T m N
  let C := chargeGrid a.p Z A N m
  refine a.direction_series_powered g D I W N X c F J B m k r H P T C
    (unitTable A (scaledTable a.p Z C N m) N m) hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,fit⟩ := data b z spot
  refine ⟨ad,?_⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend perm (prepend hf (prepend hx (prepend hb nil))))
  have hi := close (maximal M x) use (chosen_integral_inputs a.p N X a.Q c a.edges
    a.forward a.inverse a.r F m B (item use 0) (item use 1) (item use 2) (item use 3) (item use 4))
  have ctx := prepend hp (prepend hi (prepend spot (prepend fit nil)))
  have h := (item ctx 2).andE₁
  have h' := (item ctx 2).andE₂.andE₁
  have form := gamma_item_well_formed a.p N X a.Q c a.edges a.forward F m b z h h'
  exact close (maximal M x) ctx (budget_claim a.p (pw a.p a.J) D I N A B m G Z b z
    (item ctx 0) (item ctx 1) h h' form (item ctx 3))

#print axioms budget_direction_series

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
