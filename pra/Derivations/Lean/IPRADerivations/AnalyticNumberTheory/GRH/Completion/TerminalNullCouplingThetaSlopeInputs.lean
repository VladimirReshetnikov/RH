import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEulerInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalarMap

/-! # Project the explicit slope in the original algebra

Only the twist needs to be formed over the extension in the inert
case. The two Euler equations use the same multiplier before and
after applying the forward homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 3650000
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

def relationAtForm (s : CurveBranch) (Ω : Set (Fm PTm 1)) (p k F R S d L Y : PTm 1) : Prop :=
  match s with
  | .ramified =>
    ∃ a W : PTm 1, neg (dvd p a) ∈ Ω ∧
      twistRelation p k F R S d L one (primeLift p k F R S a) (inverseWeight p a) W Y ∈ Ω
  | .inert =>
    ∃ (φ ψ : PTm 2) (J r t u v Z g V W : PTm 1),
      let N := wordLength d L
      splitCoeffMap φ ψ (pw p k) F R S J r t u v ∈ Ω ∧
      neg (dvd p g) ∈ Ω ∧ inverseNormResidue p k J r t Z g V ∈ Ω ∧
      twistRelation p k J r t d L two (coeffLift p k J r t Z) g W (jetMap φ N u Y) ∈ Ω

def CurveBranch.period (s : CurveBranch) (p : PTm n) :=
  match s with
  | .ramified => pred (pw p one)
  | .inert => pred (pw p two)

def slopeInputs (s : CurveBranch) (Ω : Set (Fm PTm 1)) (l f : PTm 2)
    (p k F R S X d L W a h z u : PTm 1) : Prop :=
  let q := pw p k
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let B := inst2 l i z
    let Y := curveAtForm p k F R S X d L a h B
    jetSupport wordMask (pairT d L) q F N B ∈ Ω ∧
    wordHomogeneous q F d L one B ∈ Ω ∧
    slopeAgreement p k F R S X d L a h B (inst2 f i u) (s.period p) ∈ Ω ∧
    relationAtForm s Ω p k F R S d L Y

theorem euler_at_form_of_relation (s : CurveBranch) (p k F R S d L Y H U : PTm 1)
    (pos : le one (pw p k) ∈ theory M x)
    (data : projectedSlopes (pw p k) F R S d L (s.period p) (succ p) Y H U ∈ theory M x)
    (rel : relationAtForm s (theory M x) p k F R S d L Y) :
    eulerAtForm s (theory M x) p k F R S d L Y H := by
  cases s with
  | ramified =>
    obtain ⟨a,W,ha,test⟩ := rel
    have ctx := prepend test (prepend data (by simp [Uses] : Uses (theory M x) []))
    exact ⟨a,W,U,ha,close (maximal M x) ctx
      (euler_match_of_slopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0) (item ctx 1))⟩
  | inert =>
    obtain ⟨φ,ψ,J,r,t,u,v,Z,g,V,W,maps,hg,res,test⟩ := rel
    have ctx := prepend test (prepend data (prepend maps (prepend pos
      (by simp [Uses] : Uses (theory M x) []))))
    have hom := (item ctx 2).andE₂.andE₂.andE₁
    have scal := hom_nat_scale_of_coeff_hom φ _ _ _ _ _ _ _ _ _ (item ctx 3) (item ctx 3) hom
    have moved := projected_slopes_map φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal (item ctx 1)
    exact ⟨φ,ψ,J,r,t,u,v,Z,g,V,W,jetMap φ (wordLength d L) u U,maps,hg,res,close (maximal M x) ctx
      (euler_match_of_slopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0) moved)⟩

theorem euler_of_slope_inputs (s : CurveBranch) (a : FamilyNetwork 1)
    (l f : PTm 2) (H b D I d R S U V T Z A B k r h z u : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (hd : le one d ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (tests : slopeInputs s (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u) :
    eulerInputs s (theory M x) l f a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,hom,eq,rel⟩ := tests i hi
  have ctx := prepend hp (prepend hd (prepend packet (prepend row (prepend form (prepend hom
    (prepend eq (by simp [Uses] : Uses (theory M x) [])))))))
  have bounds := (item ctx 2).andE₂.andE₂.andE₂.andE₂.andE₂
  have corr := item ctx 3
  have dim := le_trans Common.one_le_two bounds.andE₁
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  have data := curve_projected_slopes _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0) hq dim bounds.andE₂.andE₁
    corr.andE₁ corr.andE₂.andE₁ (item ctx 4) (item ctx 5) (item ctx 6)
  exact ⟨form,close (maximal M x) ctx (word_linear_vanish _ _ _ _ _ (item ctx 5)),
    euler_at_form_of_relation s _ _ _ _ _ _ _ _ _ _
      (close (maximal M x) ctx (le_trans Common.one_le_two hq)) (close (maximal M x) ctx data) rel⟩

#print axioms euler_at_form_of_relation
#print axioms euler_of_slope_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
