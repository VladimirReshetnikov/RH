import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedInputs

/-! # Check two Euler equations and one integral twist at each form

Use the generator test on the lifted coefficient and the same
logarithmic derivative in the original and projected equations. -/

set_option autoImplicit false
set_option maxHeartbeats 3850000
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

def eulerAtForm (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p k F R S d L Y H : PTm 1) : Prop :=
  match s with
  | .ramified =>
    ∃ a W U : PTm 1, neg (dvd p a) ∈ Ω ∧
      eulerMatch p k F R S d L one (primeLift p k F R S a) (inverseWeight p a) W Y H U ∈ Ω
  | .inert =>
    ∃ (φ ψ : PTm 2) (J r t u v Z g V W U : PTm 1),
      let N := wordLength d L
      splitCoeffMap φ ψ (pw p k) F R S J r t u v ∈ Ω ∧
      neg (dvd p g) ∈ Ω ∧ inverseNormResidue p k J r t Z g V ∈ Ω ∧
      eulerMatch p k J r t d L two (coeffLift p k J r t Z) g W (jetMap φ N u Y) (jetMap φ N u H) U ∈ Ω

def eulerInputs (s : CurveBranch) (Ω : Set (Fm PTm 1)) (l f : PTm 2)
    (p k F R S X d L W a h z u : PTm 1) : Prop :=
  let q := pw p k
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let B := inst2 l i z
    let Y := curveAtForm p k F R S X d L a h B
    jetSupport wordMask (pairT d L) q F N B ∈ Ω ∧
    jetVanish q F N B (FiniteSeries.wordBlock d L) ∈ Ω ∧
    eulerAtForm s Ω p k F R S d L Y (inverseCorrection p k F R S X d L (inst2 f i u))

theorem computed_of_euler_inputs (s : CurveBranch) (a : FamilyNetwork 1)
    (l f : PTm 2) (H b D I d R S U V T Z A B k r h z u : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (valid : s.guard a.p ∈ theory M x)
    (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (tests : eulerInputs s (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u) :
    computedInputs (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,ord,seed⟩ := tests i hi
  refine ⟨form,ord,?_⟩
  let L := volume (curveNetwork s a H d).Q b a.m
  let X := MonicBasis.basis (pw a.p (d+d)) D one
  cases s with
  | ramified =>
    obtain ⟨w,W,U₀,hw,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (prepend ord
      (prepend valid (prepend hw (prepend matchY (by simp [Uses] : Uses (theory M x) [])))))))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have corr := item ctx 3
    have dim := le_trans Common.one_le_two bounds.andE₁
    exact close (maximal M x) ctx (curve_prime_euler_divisible a.p D R S X d L r h
      (inst2 l i z) (inst2 f i u) w W U₀ (item ctx 0) (item ctx 1) dim bounds.andE₂.andE₁
      corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8))
  | inert =>
    obtain ⟨φ,ψ,J,P,Q,u₀,v₀,w,g,H₀,W,U₁,maps,hg,res,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (prepend ord
      (prepend maps (prepend hg (prepend res (prepend matchY (by simp [Uses] : Uses (theory M x) []))))))))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have corr := item ctx 3
    have dim := le_trans Common.one_le_two bounds.andE₁
    exact close (maximal M x) ctx (curve_square_euler_divisible φ ψ a.p D R S X d L r h
      (inst2 l i z) (inst2 f i u) J P Q u₀ v₀ w g H₀ W U₁ (item ctx 0) (item ctx 1) dim bounds.andE₂.andE₁
      corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8) (item ctx 9))

#print axioms computed_of_euler_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
