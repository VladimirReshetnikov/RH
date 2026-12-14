import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedInputs
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds

/-! # Compute the twist at each form from residue data

Use a scalar lift at a ramified prime. At an inert prime the inverse
norm condition and both product tests can be checked after a split
extension of the parameter algebra. -/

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

def seedAtForm (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p k F R S d L Y E : PTm 1) : Prop :=
  match s with
  | .ramified =>
    ∃ a W : PTm 1, neg (dvd p a) ∈ Ω ∧
      twistMatch p k F R S d L one (primeLift p k F R S a) (inverseWeight p a) W Y E ∈ Ω
  | .inert =>
    ∃ (φ ψ : PTm 2) (J r t u v Z g V W : PTm 1),
      let N := wordLength d L
      splitCoeffMap φ ψ (pw p k) F R S J r t u v ∈ Ω ∧
      neg (dvd p g) ∈ Ω ∧ inverseNormResidue p k J r t Z g V ∈ Ω ∧
      twistMatch p k J r t d L two (coeffLift p k J r t Z) g W (jetMap φ N u Y) (jetMap φ N u E) ∈ Ω

def seedInputs (s : CurveBranch) (Ω : Set (Fm PTm 1)) (l f : PTm 2)
    (p k F R S X d L W a h z u : PTm 1) : Prop :=
  let q := pw p k
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let B := inst2 l i z
    let Y := curveAtForm p k F R S X d L a h B
    jetSupport wordMask (pairT d L) q F N B ∈ Ω ∧
    jetVanish q F N B (FiniteSeries.wordBlock d L) ∈ Ω ∧
    seedAtForm s Ω p k F R S d L Y (clearedExp p k F R S X d L (inst2 f i u) (quo d two))

theorem computed_of_seed_inputs (s : CurveBranch) (a : FamilyNetwork 1)
    (l f : PTm 2) (H b D I d R S U V T Z A B k r h z u : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (tests : seedInputs s (theory M x) l f a.p (d+d) D R S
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
    obtain ⟨w,W,hw,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (prepend ord
      (prepend hw (prepend matchY (by simp [Uses] : Uses (theory M x) []))))))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have corr := item ctx 3
    have pos := le_trans (item ctx 1) (le_add_right d d)
    have dim := le_trans Common.one_le_two bounds.andE₁
    exact close (maximal M x) ctx (curve_twist_divisible a.p (d+d) D R S X d L r h
      (inst2 l i z) (inst2 f i u) one _ _ W (item ctx 0) pos dim bounds.andE₂.andE₁ (le_add_right d d)
      corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5)
      (prime_twist_equations _ _ _ _ _ _ _ w _ _ _ (item ctx 0) pos dim bounds.andE₂.andE₁
        (item ctx 6) (item ctx 7)))
  | inert =>
    obtain ⟨φ,ψ,J,P,Q,u₀,v₀,w,g,H₀,W,maps,hg,res,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (prepend ord
      (prepend maps (prepend hg (prepend res (prepend matchY (by simp [Uses] : Uses (theory M x) []))))))))))
    have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
    have corr := item ctx 3
    have pos := le_trans (item ctx 1) (le_add_right d d)
    have dim := le_trans Common.one_le_two bounds.andE₁
    have ext := item ctx 6
    exact close (maximal M x) ctx (curve_extension_divisible φ ψ a.p (d+d) D R S X d L r h
      (inst2 l i z) (inst2 f i u) J P Q u₀ v₀ two _ g W (item ctx 0) pos dim bounds.andE₂.andE₁ (le_add_right d d)
      corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5) ext
      (square_twist_equations _ _ _ _ _ _ _ w _ H₀ _ _ _ (item ctx 0) pos ext.andE₁ ext.andE₂.andE₁
        (item ctx 7) (item ctx 8) (item ctx 9)))

#print axioms computed_of_seed_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
