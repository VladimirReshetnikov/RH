import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSamplePowered
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentIntegral
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! A polynomial expression for each record scalar reduces all combined integrality tests to coefficient valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPrimeValuation (nonzero)
open Primes (prime)
open TerminalJetChain (second)
open FamilyNetwork (sharedIntegral fixed_width)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def polynomialColumn (T u : PTm 1) (V : PTm 2) (s : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ i : PTm 1, lt i (size a) ∈ Ω →
      (powerScalar (entry (inst2 V i (var 0)) s) ≐
        RationalFiniteFubini.row (second B (powers a.Q (side a) R E)) i L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      covers a.p u (inst2 B j (var 0)) (mass a T) ∈ Ω)

def polynomialSamples (T u : PTm 1) (V : PTm 2) (H : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s H ∈ Ω → polynomialColumn a T u V s Ω

theorem shared_integral (g : Generated M x) (T P b l u : PTm 1) (V : PTm 2) (H : PTm 1)
    (hp : prime a.p ∈ theory M x) (nz : nonzero (mass a T) ∈ theory M x)
    (data : polynomialSamples a T u V H (theory M x)) :
    sharedIntegral (theory M x) a.p (coefficients a T P b l (pw a.p u)) V (size a) H := by
  intro s hs _live
  obtain ⟨R,L,B,E,eval,paid⟩ := data s hs
  refine FamilyNetwork.moment_integral g _ _ _ B (powers a.Q (side a) R E) _ _ L _ s hp ?_ ?_
  · intro i hi
    rw [sample_slot_scalar_at,fixed_width]
    exact of_derivation (ipra_uses [hs, eval i hi])
      ((RationalArithmetic.select_one _ _ _ (Totatives.sg_lt Prf.hyp0)).eqTrans Prf.hyp1)
  · intro j hj
    exact of_derivation (ipra_uses [hp, nz, paid j hj])
      (charged_moment a T P b l u R _ j E Prf.hyp0 Prf.hyp1 Prf.hyp2)

#print axioms shared_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
