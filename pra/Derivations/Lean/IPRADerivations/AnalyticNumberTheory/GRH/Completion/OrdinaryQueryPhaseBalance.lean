import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInverseAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseWindow

/-! # Comparing the two prime sums with the remaining column costs

At the clearing power the prescribed multiplier and both column
groups admit bounds on the same factorial mesh. The rank and the
mesh for the phase basis are fixed by the grid. The only role of the
norm pair in the estimate is to supply the common sampling parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 6970000
set_option maxRecDepth 65500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)
open RationalLogarithmRate (bounded_divide_of_joint_rate)
open RHEndpointUnit (cutoff)

variable (w : NormPair) (q : Request) (u : GaussianWitness)

def phaseBalance :=
  let r := u.phaseRank q
  let v := (u.phaseOrbit q).frame.trace.columns
  let M := (u.phaseOrbit q).M
  let e := samplePower q
  let K := liftCoefficient q
  let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
  let c := w.factors.price q
  let σ := windowPrice q r v M c.mesh c.horizon
  zle (ZT.ofNat (K*E)*σ + ZT.ofNat (orderScale q M)*w.jointLiftUpper q r v e)
    (ZT.ofNat (orderScale q M*K)*w.phaseSaving q r v e M)

theorem phase_price_of_balance {D : PRAModel} {x : D.V}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (fit : w.phaseBalance q u ∈ theory D x) :
    u.phasePrice q (samplePower q) ∈ theory D x := by
  let e := samplePower q
  let r := u.phaseRank q
  let v := (u.phaseOrbit q).frame.trace.columns
  let M := (u.phaseOrbit q).M
  let c := w.factors.price q
  have clock := of_derivation (ipra_uses [guard]) (w.factors.price_window q Prf.hyp0)
  simp only [mem_and_iff] at clock
  have rate := u.phase_multiplier_window q c.mesh c.horizon hN guard
    clock.1 clock.2.1 clock.2.2.1
  ipra_derive [guard,fit,rate]
  have ranks := ((u.phase_lift_ranks q hN).impI.ofNil.impE guard).andE₁
  dsimp only [liftRanks] at ranks
  ipra_rcases ranks as ⟨_,_,hr,rv,_,_,_,gap,_⟩
  have scales := price_scales q guard
  have inv := w.inverse_allowance q u e hN guard
  have joint := w.joint_lift_upper q r v e hN guard hr rv (Common.one_le_succ _) gap
  exact bounded_divide_of_joint_rate (X := u.phaseMultiplier q e) (price := liftOrder q v e)
    (order_scale_positive q M) (factorial_positive c.horizon) scales.andE₁ scales.andE₂ rate inv joint fit

theorem rh_of_phase_balance_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
           ∃ (w : NormPair) (j : PTm 1), w.phaseBalance s (GaussianWitness.forGrid j) ∈ theory D x) :
    RHDerivable := by
  apply rh_of_phase_price_at_cutoff
  intro s D x gen dom
  obtain ⟨w,j,fit⟩ := h D x gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨j,_,w.phase_price_of_balance s _ hN (dom.ordinary_supply cutoff) fit⟩

#print axioms phase_price_of_balance
#print axioms rh_of_phase_balance_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
