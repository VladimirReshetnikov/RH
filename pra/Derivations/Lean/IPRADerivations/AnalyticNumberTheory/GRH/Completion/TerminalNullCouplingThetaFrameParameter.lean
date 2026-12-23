import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerInertTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFrameJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStage
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # The Fourier curve conditions from the parameter packet

The branch fixes both widths. The correction has coefficients in
the weighted binomial packet. Its reduction uses the zero relation.
In the inert case the extension used for the twist must map to the
chosen tower over the parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open Primes (prime)
open WordPacket (truncatedPacket)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem CurveBranch.parameter_bounds (s : CurveBranch) (p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (guard : Γ ⊢[PRAAx] s.guard p) :
    Γ ⊢[PRAAx] le two (s.rate p) ⋏ le (p+one) (s.denominator p) := by
  cases s with
  | inert => exact .andI (ExponentialScales.inert_degree p hp.andE₁) (ExponentialScales.inert_width p hp)
  | ramified =>
    exact .andI (PhiLower.two_le_odd_prime_sub_one hp guard)
      (ExponentialScales.ramified_width p (PhiLower.three_le_of_odd_prime hp guard))

def frameParameterData (v : FamilyNetwork 1) (d D c u : PTm 1) :=
  towerParameterData v d (D*c) (succ (succ (D*c))) D c zero u

def frameResidueData (v : FamilyNetwork 1) (D I c : PTm 1) :=
  let N := succ (succ (D*c))
  let G := I*c
  let J := truncatedPacket v.p c (polynomial v.p c) N I
  packedEvalData v.p G J zero
    (packedEval v.p G J zero (MonicBasis.basis v.p G one) (succ c) (fieldSequence v.p c N)) I

def parameterTest (s : CurveBranch) (v : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (d D c u a h : PTm 1) : Prop :=
  let p := v.p
  let q := pw p (d+d)
  match s with
  | .ramified =>
    let R := weightedRoot q p u
    seriesTest .ramified Ω p (d+d) D R zero d
      (curveSeries p (d+d) D R zero (MonicBasis.basis q D one) d a h)
  | .inert =>
    let F := D*c
    let N := succ (succ F)
    let A := fieldSequence p c N
    let U := towerScalarUnit v d F u
    let R := towerRelation v d F N A D U
    let Y := towerParameter v d F N A D c zero U
    ∃ (φ : PTm 2) (J r t X z : PTm 1),
      le one J ∈ Ω ∧ lt r (pw q J) ∈ Ω ∧ coeffHom φ q J r t q F R zero z ∈ Ω ∧
      (inst2 φ X z ≐ Y) ∈ Ω ∧ inertParameterTwist Ω p (d+d) D d a h J r t X

variable {M : PRAModel} {x : M.V}

theorem frame_curve_of_parameter (s : CurveBranch) (v : FamilyNetwork 1) (gen : Generated M x)
    (f : PTm 2) (d c u a h C X w : PTm 1)
    (hp : prime v.p ∈ theory M x) (guard : s.guard v.p ∈ theory M x)
    (hd : le one d ∈ theory M x) (hc : le two c ∈ theory M x) :
    let D := s.denominator v.p
    let I := s.rate v.p
    let q := pw v.p (d+d)
    let R := weightedRoot q v.p u
    let y := frameParameterData v d D c u
    let z := frameResidueData v D I c
    correctionOrder f q D w ∈ theory M x →
    slopeRows f v.p (d+d) D R zero (MonicBasis.basis q D one) d a h (s.period v.p) w ∈ theory M x →
    projectedTable f v.p I d w (s.reducedSeries v.p I zero zero d C X) ∈ theory M x →
    parameterTest s v (theory M x) d D c u a h →
    frameCurve s v (theory M x) (composeBody f packedEvalBody) d D I c u
      (inst2 packedEvalBody C z) (inst2 packedEvalBody X z)
      (inst2 packedEvalBody a y) (inst2 packedEvalBody h y) (pairT w y) := by
  intro D I q R y z low rows table test
  let F := D*c
  let G := I*c
  let N := succ (succ F)
  have hI := (mem_and_iff.mp (ipra_fact [hp,guard] => s.parameter_bounds v.p hp guard)).1
  obtain ⟨cut,hs⟩ := mem_and_iff.mp (ipra_fact [hp] => s.scale_laws v.p hp)
  obtain ⟨_,_,hG,hF,hcN⟩ := frame_dimensions (v := v) hp hs cut hc
  have hD := ipra_fact [hI,cut] => le_trans hI cut
  have hq := ipra_fact [hp,hd] => le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have hR := ipra_fact [hq,hD] => weighted_root_lt q v.p D u
    (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hD)
  have rel := ipra_fact [hq,hD] => MonicCoefficients.weighted_root_power q v.p D zero u hq hD
  have hFD : (D*c ≐ F) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  have hGI : (I*c ≐ G) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  have size : lt (succ F) N ∈ theory M x := by ipra_derive []; exact le_refl _
  have split := ipra_fact [cut] => (eq_add_of_le cut).eqSymm
  obtain ⟨order,slopes⟩ := tower_slopes_of_parameter v f D R zero F N c zero u d a h
    (s.period v.p) w hp hd hD hR rel hF hFD size hcN low rows
  have red := tower_reduced_correction_of_table s v gen f D I (monus D I) zero F G N c zero zero
    u d C X w hp hd hF hFD size hG hGI split hcN hI table
  refine ⟨order,red,slopes,?_⟩
  cases s with
  | ramified =>
    exact tower_series_test_of_parameter_ramified v D R zero F N c zero u d a h hp hd
      hD hR rel hF hFD size hcN test
  | inert =>
    obtain ⟨φ,J,r,t,W,b,hJ,hr,hom,image,twist⟩ := test
    let A := fieldSequence v.p c N
    let U := towerScalarUnit v d F u
    let T := towerRelation v d F N A D U
    let Y := towerParameter v d F N A D c zero U
    have hT : lt T (pw q F) ∈ theory M x := by
      ipra_derive [hq]
      exact generator_relation_lt q F _ (le_trans Common.one_le_two hq)
    exact inert_series_test_of_parameter φ v.p (d+d) D d a h J r t W F T zero Y b hp
      (by ipra_derive []; exact le_add_right d d) hq hJ hr
      (ipra_fact [hF] => le_trans Common.one_le_two hF) hT hom image twist

#print axioms CurveBranch.parameter_bounds
#print axioms frame_curve_of_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
