import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedInputs

/-! # A cyclic norm criterion at each form

The witness for the single twist relation can vary with the form.
The precision and the two curve parameters are shared. -/

set_option autoImplicit false
set_option maxHeartbeats 3370000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def twistedInputs (Ω : Set (Fm PTm 1)) (l f : PTm 2)
    (p k F R S X d L W a h z u : PTm 1) : Prop :=
  let q := pw p k
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let B := inst2 l i z
    let Y := curveAtForm p k F R S X d L a h B
    jetSupport wordMask (pairT d L) q F N B ∈ Ω ∧
    jetVanish q F N B (FiniteSeries.wordBlock d L) ∈ Ω ∧
    ∃ e v t C : PTm 1,
      let m := pred (pw p e)
      let E := clearedExp p k F R S X d L (inst2 f i u) (quo d two)
      le one e ∈ Ω ∧ jetSupport wordMask (pairT d L) q F N C ∈ Ω ∧
      (Y ≐ jetMul q F R S N (wordTwist q F R S d L v t Y) (wordDilation q F d L p C)) ∈ Ω ∧
      (twistOrbit q F R S d L v t Y m ≐ Y) ∈ Ω ∧
      (twistNorm q F R S d L v t Y m ≐ jetPower q F R S N E m) ∈ Ω

theorem computed_of_twisted_inputs (s : CurveBranch) (a : FamilyNetwork 1)
    (l f : PTm 2) (H b D I d R S U V T Z A B k r h z u : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (tests : twistedInputs (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u) :
    computedInputs (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,ord,e,v,t,C,he,hW,step,cycle,norm⟩ := tests i hi
  refine ⟨form,ord,?_⟩
  let L := volume (curveNetwork s a H d).Q b a.m
  let X := MonicBasis.basis (pw a.p (d+d)) D one
  have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (
    prepend ord (prepend he (prepend hW (prepend step (
    prepend cycle (prepend norm (by simp [Uses] : Uses (theory M x) [])))))))))))
  have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
  have corr := item ctx 3
  exact close (maximal M x) ctx (curve_cycle_divisible a.p (d+d) D R S X d L r h
    (inst2 l i z) (inst2 f i u) e v t C (item ctx 0) (le_trans (item ctx 1) (le_add_right d d))
    (le_trans Common.one_le_two bounds.andE₁) bounds.andE₂.andE₁ (le_add_right d d) (item ctx 6)
    corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5)
    (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 10))

#print axioms computed_of_twisted_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
