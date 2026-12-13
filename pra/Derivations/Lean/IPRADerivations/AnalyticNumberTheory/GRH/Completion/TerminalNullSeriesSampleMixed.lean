import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleCharge

/-! The mixed one-direction budget gives a common charge. The gamma
columns need no divisibility checks sample by sample when the combined
scalar is already known to be integral. -/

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

theorem residual_at (P D I F T m N b z : PTm 1)
    (hb : lt b m ∈ theory M x) (hz : lt z (succ N) ∈ theory M x)
    (h : a.oneDirection P D I F b (tableItem T b z) ∈ theory M x) :
    let V := pw a.p a.J
    let G := a.gradeGrid D I F T m N
    let Z := a.pairingGrid P F T m N
    let C := residualGrid a.p Z N m
    le one (tableItem Z b z) ∈ theory M x ∧
      le (tableItem G b z) (V*I + V*D*tableItem C b z) ∈ theory M x := by
  intro V G Z C
  have ctx := prepend hb (prepend hz (prepend h (by simp [Uses] : Uses (theory M x) [])))
  have fit : oneBudget a.p V D I (tableItem G b z) (tableItem Z b z) ∈ theory M x := by
    apply close (maximal M x) ctx
    unfold G Z oneBudget
    ipra_rw [a.grade_grid_at D I F T m N b z (item ctx 0) (item ctx 1),
      a.pairing_grid_at P F T m N b z (item ctx 0) (item ctx 1)] using [FactorVector.subst_val]
    exact item ctx 2
  refine ⟨fit.1,?_⟩
  have use := prepend fit ctx
  apply close (maximal M x) use
  unfold C
  ipra_rw [residual_grid_at a.p Z N m b z (item use 1) (item use 2)]
  exact residual_grade _ _ _ _ _ _ (item use 0)

theorem mixed_samples_powered (g : Generated M x) (D I P L : PTm 1) (weights W : PTm 2)
    (N : PTm 1) (X : PTm 2) (c F J : PTm 1) (B : PTm 2) (m k r H T : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F m a.r ∈ theory M x)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      let Y := inst2 X i (var 0)
      integralVariables a.p N Y (a.Q*c) ∈ theory M x ∧ noConstants Y (a.Q*c) ∈ theory M x ∧
      coefficients a.p (inst2 B i (var 0)) m ∈ theory M x ∧
      coefficients a.p (inst2 W i (var 0)) (succ N) ∈ theory M x ∧
      ∀ b z : PTm 1, seriesSpot a.p N (a.networkGamma N Y c F m)
          (chosenExponents a.edges F m) J m k b z ∈ theory M x →
        indicesAdmissible a.Q a.N a.degree (tableItem T b z) ∈ theory M x ∧
        a.oneDirection P D I F b (tableItem T b z) ∈ theory M x)
    (check : sharedIntegral (theory M x) a.p weights
      (a.networkSampleProgram D I P W N X c F J B m k r H T
        (residualGrid a.p (a.pairingGrid P F T m N) N m))
      L (seriesCount a.p N J m (succ (H*N+k)) H)) :
    a.poweredCoefficient D I (theory M x) P
      (RationalFiniteSum.sum (blendBody weights (a.networkSamples D I W N X c F J B m k r H)) L (var 0)) := by
  let C := residualGrid a.p (a.pairingGrid P F T m N) N m
  refine a.network_samples_powered g D I P L weights W N X c F J B m k r H T C hp hD perm hf ?_ check
  intro i hi
  obtain ⟨hx,h0,hb,hw,spots⟩ := data i hi
  refine ⟨hx,h0,hb,hw,?_⟩
  intro b z spot
  obtain ⟨ad,h⟩ := spots b z spot
  exact ⟨ad,a.residual_at P D I F T m N b z spot.1 spot.2.1 h⟩

#print axioms residual_at
#print axioms mixed_samples_powered

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
