import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleSeries

/-! Apply the grid integrality bound to the actual sampled network series. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPrimeValuation (nonzero)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)
open TerminalJetChain (second)
open FamilyNetwork (sharedIntegral fixed_width)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def networkReadout (T D I P u : PTm 1) (Y : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (W : PTm 2) (N : PTm 1) (A : PTm 2) (E J : PTm 1) (B : PTm 2)
      (m k r H G Z C : PTm 1) (U : PTm 2),
    (∀ i : PTm 1, lt i (size a) ∈ Ω →
      (inst2 Y i (var 0) ≐ inst2 (sampleSeries a.p D I W N A J B m k r H) i (var 0)) ∈ Ω ∧
      a.sampleData Ω D I (inst2 W i (var 0)) N (inst2 A i (var 0)) E J
        (inst2 B i (var 0)) m k P G Z C (inst2 U i (var 0))) ∧
    polynomialSamples a T u
      (sampleProgram a.p (pw a.p a.J) D I W N A J B m (succ (H*N+k)) k r H G Z C U)
      (seriesCount a.p N J m (succ (H*N+k)) H) Ω

theorem weighted_jet (g : Generated M x) (T D I P b l u : PTm 1) (Y : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (nz : nonzero (mass a T) ∈ theory M x)
    (read : networkReadout a T D I P u Y (theory M x)) :
    a.poweredCoefficient D I (theory M x) P
      (RationalFiniteSum.sum (blendBody (coefficients a T P b l (pw a.p u)) Y) (size a) (var 0)) := by
  obtain ⟨W,N,A,E,J,B,m,k,r,H,G,Z,C,U,data,pay⟩ := read
  let V := coefficients a T P b l (pw a.p u)
  obtain ⟨R,L,live,eq⟩ := a.sample_series_powered g D I P (size a) V W N A E J B m k r H G Z C U
    hp hD (fun i hi => (data i hi).2) (shared_integral a g T P b l u _ _ hp nz pay)
  have matchSum := sum_in_model g (blendBody V Y)
    (blendBody V (sampleSeries a.p D I W N A J B m k r H)) (size a) (var 0) (var 0) (by
      intro i hi
      rw [blend_body_at, blend_body_at]
      have ctx := prepend (data i hi).1 (by simp [Uses] : Uses (theory M x) [])
      exact close (maximal M x) ctx
        (RationalAlgebra.multiply_congr (.eqRefl _) (item ctx 0)))
  have ctx := prepend matchSum (prepend eq (by simp [Uses] : Uses (theory M x) []))
  exact ⟨R,L,live,close (maximal M x) ctx ((item ctx 0).eqTrans (item ctx 1))⟩

#print axioms weighted_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
