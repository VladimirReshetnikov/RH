import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntermediate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSupplyEndpoint

/-! The selected twist already supplies the progression divisibility at the query. Domination pays the entire prime-supply floor, so no guard on the input needs to be assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalRateAccount (item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open BlockNodesLift (subst_source)
open NearRowsBlockGrid (lift liftInputs)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

theorem selected_query (r : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx]
      source r.movingInputs.leftModulus r.movingInputs.twist ⋏
      dvd (num 18480) r.movingInputs.leftModulus ⋏
      dvd r.movingInputs.leftModulus (two*(r.movingInputs.twist+one)) := by
  have hT : ([] : List (Fm PTm 1)) ⊢[PRAAx] le one r.frame.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid _ hN))
  have e := (OrdinaryInvolutionSelection.guards r.frame hT).subst
    (fun _ : Fin 1 => (fstT (sndT (var 0)) : PTm 1))
  simp only [List.map_nil,Fm.subst_and,subst_source,subst_dvd,PTm.subst_num,
    PTm.subst_mul,PTm.subst_add,one,two,PTm.subst_succ,PTm.subst_zero] at e
  simp only [movingInputs,liftInputs,queryPairedSource,lift,RHContourQuery.lift,
    scalarAt,Syn.subst_subst,subst_fstT,Syn.subst_var,one,two]
  exact e

theorem dominates.supply (h : dominates M x) (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    r.supplyGuard t ∈ theory M x := by
  have e := selected_query r hN
  have far : le (cutoffWithSupply supplyThreshold r.movingInputs (movingOrder t)) cutoffCoordinate
      ∈ theory M x := by
    rw [← r.supply_lift t]
    exact h _
  have use := ipra_uses [far]
  have large := le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (item use 0))
  exact of_derivation use (.andI (.andI e.andE₁.wk large)
    (.andI e.andE₂.andE₂.wk Prf.hyp0))

theorem dominates.ordinary_supply (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    r.supplyGuard r.tailOrder ∈ theory M x :=
  h.supply ((ordinary y).actual RHEndpointUnit.cutoff y) _ (le_add_left _ _)

#print axioms selected_query
#print axioms dominates.supply
#print axioms dominates.ordinary_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
