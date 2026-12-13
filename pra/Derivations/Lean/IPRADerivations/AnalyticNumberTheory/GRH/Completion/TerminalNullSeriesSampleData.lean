import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPowered

/-! One table of admissible directions supplies the shared grades
and pairings. Each gamma coefficient is divided exactly by its pairing
and assigned prime power, postponing the integral test to the column. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def sampleDirections (Ω : Set (Fm PTm 1)) (D I P N X c F J m k T C : PTm 1) : Prop :=
  let G := a.gradeGrid D I F T m N
  let Z := a.pairingGrid P F T m N
  ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m)
      (chosenExponents a.edges F m) J m k b z ∈ Ω →
    indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ Ω ∧
    le one (tableItem Z b z) ∈ Ω ∧
    le (tableItem G b z) (pw a.p a.J*I + pw a.p a.J*D*tableItem C b z) ∈ Ω

def networkSampleData (Ω : Set (Fm PTm 1)) (D I P W N X c F J B m k T C : PTm 1) : Prop :=
  integralVariables a.p N X (a.Q*c) ∈ Ω ∧ noConstants X (a.Q*c) ∈ Ω ∧
    coefficients a.p B m ∈ Ω ∧ coefficients a.p W (succ N) ∈ Ω ∧
    a.sampleDirections Ω D I P N X c F J m k T C

theorem network_sample_data (D I P W N X c F J B m k T C : PTm 1)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (hf : labelRange F m a.r ∈ theory M x)
    (h : a.networkSampleData (theory M x) D I P W N X c F J B m k T C) :
    let A := a.networkGamma N X c F m
    let G := a.gradeGrid D I F T m N
    let Z := a.pairingGrid P F T m N
    a.sampleData (theory M x) D I W N A (chosenExponents a.edges F m) J B m k P G Z C
      (unitTable A (scaledTable a.p Z C N m) N m) := by
  intro A G Z
  obtain ⟨hx,h0,hb,hw,data⟩ := h
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend perm (prepend hf (prepend hx (prepend h0 (prepend hb nil)))))
  refine ⟨close (maximal M x) ctx (chosen_integral_inputs a.p N X a.Q c a.edges
    a.forward a.inverse a.r F m B (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 5)),
    close (maximal M x) ctx (chosen_inputs a.p N X a.Q c a.edges
      a.forward a.inverse a.r F m (item ctx 1) (item ctx 2) (item ctx 4)),hw,?_⟩
  intro b z spot
  obtain ⟨ad,pos,grade⟩ := data b z spot
  refine ⟨?_,a.grid_realized P D I F T m N b z hp hf spot.1 spot.2.1 ad⟩
  have use := prepend hp (prepend spot (prepend pos (prepend grade nil)))
  have i := (item use 1).andE₁
  have j := (item use 1).andE₂.andE₁
  have form := gamma_item_well_formed a.p N X a.Q c a.edges a.forward F m b z i j
  exact close (maximal M x) use (quotient_input_ratio a.p (pw a.p a.J) D I N A m G Z C b z
    (item use 0) i j form (item use 2) (item use 3))

#print axioms network_sample_data

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
