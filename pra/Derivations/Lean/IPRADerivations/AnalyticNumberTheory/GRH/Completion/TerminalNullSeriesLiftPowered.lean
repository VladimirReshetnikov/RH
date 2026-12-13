import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftReplay

/-! Coefficient criteria for actual networks. Direction indices alone
suffice in the low-grade unit case. In general supply charged scalar quotients. -/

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

theorem direction_series_powered (g : Generated M x) (D I W N X c F J B m k r H P T C U : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      inputClaim a.p (pw a.p a.J) D I (a.networkGamma N X c F m)
        (a.gradeGrid D I F T m N) (a.pairingGrid P F T m N) C U b z ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  refine a.network_series_powered g D I W N X c F J B m k r H P (a.gradeGrid D I F T m N)
    (a.pairingGrid P F T m N) C U hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,claim⟩ := data b z spot
  exact ⟨claim,a.grid_realized P D I F T m N b z hp hf spot.1 spot.2.1 ad⟩

theorem unit_direction_series (g : Generated M x) (D I W N X c F J B m k r H P T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ theory M x →
      indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
      le one (tableItem (a.pairingGrid P F T m N) b z) ∈ theory M x ∧
      neg (dvd a.p (tableItem (a.pairingGrid P F T m N) b z)) ∈ theory M x ∧
      le (tableItem (a.gradeGrid D I F T m N) b z) (pw a.p a.J * I) ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  refine a.unit_network_powered g D I W N X c F J B m k r H P (a.gradeGrid D I F T m N)
    (a.pairingGrid P F T m N) hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨ad,pos,unit,grade⟩ := data b z spot
  exact ⟨pos,unit,grade,a.grid_realized P D I F T m N b z hp hf spot.1 spot.2.1 ad⟩

#print axioms direction_series_powered
#print axioms unit_direction_series

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
