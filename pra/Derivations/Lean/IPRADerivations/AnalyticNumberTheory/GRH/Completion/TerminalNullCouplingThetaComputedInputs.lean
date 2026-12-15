import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledJet

/-! # Use the computed curve and prefactor programs at every form

The correction already has the required support and order from the
curve equations. The remaining local test is on the corrected source,
at the same precision and argument as the product comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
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

def computedInputs (Ω : Set (Fm PTm 1)) (l f : PTm 2)
    (p k F R S X d L W a h z u : PTm 1) : Prop :=
  let q := pw p k
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let B := inst2 l i z
    let Y := curveAtForm p k F R S X d L a h B
    jetSupport wordMask (pairT d L) q F N B ∈ Ω ∧
    jetVanish q F N B (FiniteSeries.wordBlock d L) ∈ Ω ∧
    degreeDivisible p F d L (removeExponential p k F R S X d L Y (inst2 f i u)) ∈ Ω

theorem factors_of_computed_inputs (s : CurveBranch) (a : FamilyNetwork 1)
    (l f : PTm 2) (H b D I d R S U V T Z A B k r h z u : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (tests : computedInputs (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u) :
    let L := volume (curveNetwork s a H d).Q b a.m
    let X := MonicBasis.basis (pw a.p (d+d)) D one
    let Y := curveProgram l a.p (d+d) D R S X d L r h z
    let W := prefactorProgram l f a.p (d+d) D R S X d L r h z u
    factorInputs (theory M x) Y f W a.p (d+d) D R S X d L ((b*a.m)*H) (var 0) u (var 0) := by
  intro L X Y W i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,ord,div⟩ := tests i hi
  unfold Y W
  rw [curve_program_at,prefactor_program_at]
  have ctx := prepend hp (prepend packet (prepend row (prepend form (prepend ord
    (prepend div (by simp [Uses] : Uses (theory M x) []))))))
  have data := item ctx 1
  have bounds := data.andE₂.andE₂.andE₂.andE₂.andE₂
  have corr := item ctx 2
  exact close (maximal M x) ctx (curve_at_form_factor a.p (d+d) D R S X d L r h
    (inst2 l i z) (inst2 f i u) (item ctx 0) data.andE₂.andE₁
    (le_trans Common.one_le_two bounds.andE₁) bounds.andE₂.andE₁ corr.andE₁ corr.andE₂.andE₁
    (item ctx 3) (item ctx 4) (item ctx 5))

#print axioms factors_of_computed_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
