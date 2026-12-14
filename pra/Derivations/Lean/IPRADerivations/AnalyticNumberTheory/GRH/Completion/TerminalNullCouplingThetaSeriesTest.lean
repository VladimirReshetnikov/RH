import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatrixInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTwist

/-! # Choose the character and extension once for all forms

Use the coefficient map at length d+1 for the test and at the
full packed length only after substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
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

def seriesTest (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p k F R S d Y : PTm 1) : Prop :=
  match s with
  | .ramified =>
    ∃ a : PTm 1, neg (dvd p a) ∈ Ω ∧
      integralTwist p k F R S d one (primeLift p k F R S a) (inverseWeight p a) Y ∈ Ω
  | .inert =>
    ∃ (φ ψ : PTm 2) (J r t u v Z g V : PTm 1),
      let N := succ d
      splitCoeffMap φ ψ (pw p k) F R S J r t u v ∈ Ω ∧
      neg (dvd p g) ∈ Ω ∧ inverseNormResidue p k J r t Z g V ∈ Ω ∧
      integralTwist p k J r t d two (coeffLift p k J r t Z) g (jetMap φ N u Y) ∈ Ω

theorem matrix_twists_of_series (s : CurveBranch)
    (p D I R S X d L W a h P U V : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw p (d+d)) p D I R S U V ∈ theory M x)
    (test : seriesTest s (theory M x) p (d+d) D R S d (curveSeries p (d+d) D R S X d a h)) :
    matrixTwists s (theory M x) p (d+d) D R S X d L W a h P := by
  intro i _hi
  cases s with
  | ramified =>
    obtain ⟨w,hw,check⟩ := test
    have ctx := prepend hp (prepend hd (prepend packet (prepend check
      (by simp [Uses] : Uses (theory M x) []))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have dim := le_trans Common.one_le_two bounds.andE₁
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have rel := series_relation p (d+d) D R S X d L a h P i _ _ _
      (item ctx 0) hq dim bounds.andE₂.andE₁ (item ctx 3)
    exact ⟨w,_,hw,close (maximal M x) ctx rel⟩
  | inert =>
    obtain ⟨φ,ψ,J,r,t,u,v,Z,g,H,maps,hg,res,check⟩ := test
    have ctx := prepend hp (prepend hd (prepend packet (prepend check (prepend maps
      (by simp [Uses] : Uses (theory M x) [])))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have dim := le_trans Common.one_le_two bounds.andE₁
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have rel := mapped_series_relation φ ψ p (d+d) D R S X d L a h P i J r t u v _ _ _
      (item ctx 0) hq dim bounds.andE₂.andE₁ (item ctx 4) (item ctx 3)
    exact ⟨φ,ψ,J,r,t,u,v,Z,g,H,_,maps,hg,res,close (maximal M x) ctx rel⟩

#print axioms matrix_twists_of_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
