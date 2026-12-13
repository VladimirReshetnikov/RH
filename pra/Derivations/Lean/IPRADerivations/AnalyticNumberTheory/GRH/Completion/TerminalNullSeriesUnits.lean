import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesClaim

/-! When each relevant input has a unit coordinate at grade at most
the target, the two grade and coordinate tables suffice for replay.
The multipliers and all other auxiliary tables are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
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

def unitCoordinates (Ω : Set (Fm PTm 1)) (D I N X c F J m k P G Z : PTm 1) : Prop :=
  ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N X c F m) (chosenExponents a.edges F m) J m k b z ∈ Ω →
    le one (tableItem Z b z) ∈ Ω ∧ neg (dvd a.p (tableItem Z b z)) ∈ Ω ∧
      le (tableItem G b z) (pw a.p a.J * I) ∈ Ω ∧
      outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r a.Q D I (tableItem G b z) (tableItem Z b z)

theorem unit_network_powered (g : Generated M x) (D I W N X c F J B m k r H P G Z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (hx : integralVariables a.p N X (a.Q*c) ∈ theory M x) (h0 : noConstants X (a.Q*c) ∈ theory M x)
    (hb : coefficients a.p B m ∈ theory M x) (hw : coefficients a.p W (succ N) ∈ theory M x)
    (data : a.unitCoordinates (theory M x) D I N X c F J m k P G Z) :
    a.poweredCoefficient D I (theory M x) P (a.networkSeries D I W N X c F J B m k r H) := by
  let A := a.networkGamma N X c F m
  refine a.network_series_powered g D I W N X c F J B m k r H P G Z (zeroCharges N m)
    (unitTable A Z N m) hp hD perm hf hx h0 hb hw ?_
  intro b z spot
  obtain ⟨pos,unit,grade,src⟩ := data b z spot
  refine ⟨?_,src⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend perm (prepend hf (prepend hx (prepend hb nil))))
  have hi := close (maximal M x) use (chosen_integral_inputs a.p N X a.Q c a.edges
    a.forward a.inverse a.r F m B (item use 0) (item use 1) (item use 2) (item use 3) (item use 4))
  have ctx := prepend hp (prepend hi (prepend spot (prepend pos (prepend unit (prepend grade nil)))))
  have h := (item ctx 2).andE₁
  have h' := (item ctx 2).andE₂.andE₁
  have form := gamma_item_well_formed a.p N X a.Q c a.edges a.forward F m b z h h'
  exact close (maximal M x) ctx (unit_input_claim a.p (pw a.p a.J) D I N A B m G Z b z
    (item ctx 0) (item ctx 1) h h' form (item ctx 3) (item ctx 4) (item ctx 5))

#print axioms unit_network_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
