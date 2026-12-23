import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrameParameter
import IPRADerivations.Algebra.FiniteSeries.WordTowerTranslation
import IPRADerivations.Algebra.DividedPowers.TranslatedCurveTwist

/-! # The inert test in the small quadratic extension

The same scalar u and the same precision are used in the weighted
parameter packet, its translated extension, and the Fourier tower.
The only twist to test has degree 2D, independent of the field degree. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (translatedCurveTwist translated_curve_twist)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open MonicCoefficients (translatedRelation translatedParameter translated_relation_lt)
open WordPacket (translatedTowerData translated_tower_map)
open ModularArithmetic (primePowerInverse)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

theorem inert_parameter_test (v : FamilyNetwork 1) (d c u a h δ t : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hc : le two c ∈ theory M x) (hu : neg (dvd v.p u) ∈ theory M x)
    (odd : (rem v.p two ≐ one) ∈ theory M x) (even : dvd two c ∈ theory M x)
    (miss : noRoot v.p δ ∈ theory M x) :
    let p := v.p
    let D := CurveBranch.inert.denominator p
    translatedCurveTwist p (d+d) D zero u δ t d a h ∈ theory M x →
    parameterTest .inert v (theory M x) d D c u a h := by
  intro p D twist
  let F := D*c
  let N := succ (succ F)
  let q := pw p (d+d)
  let V := towerScalarUnit v d F (primePowerInverse p (d+d) u)
  let f := polynomial p c
  let z := translatedTowerData p (d+d) c f N D zero u δ
  let r := translatedRelation q p D u δ
  let X := translatedParameter q p D t u δ
  have hD : le two D ∈ theory M x := ipra_fact [hp] => ExponentialScales.inert_degree p hp.andE₁
  have hk := ipra_fact [hd] => le_trans hd (le_add_right d d)
  have dim := ipra_fact [hD] => le_trans Common.one_le_two hD
  have hF : le two F ∈ theory M x := by
    ipra_derive [hc,dim]
    exact le_trans hc (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right c dim))
  have valid : WordField.valid p c f ∈ theory M x := by
    ipra_derive [hp,hc]
    have pos := le_trans Common.one_le_two hc
    unfold f
    ipra_rw [field_relation p c hp pos] using [WordField.subst_valid]
    exact WordField.first_valid hp pos
  have inv := frame_inverse_pair (v := v) (D := D) (c := c) N hp hd hF hu
  dsimp only at inv
  have maps := ipra_fact [valid,hk,odd,even,miss,dim,inv] =>
    translated_tower_map (N := N) (V := V) zero t u valid hk odd even miss dim (le_refl _) inv
  obtain ⟨hom,image⟩ := mem_and_iff.mp maps
  refine ⟨packedEvalBody,two*D,r,t,X,z,?_,?_,hom,image,?_⟩
  · ipra_derive [dim]
    exact le_trans Common.one_le_two (doubled_degree D dim)
  · ipra_derive [hp,hk]
    exact translated_relation_lt q p D u δ (le_trans (le_trans Common.one_le_two hp.andE₁) (le_base_pw hk))
  · have tests := ipra_fact [hp,hk,hD,odd,miss,twist] =>
      translated_curve_twist p (d+d) D zero u δ t d a h hp hk hD odd miss twist
    obtain ⟨hg,rest⟩ := mem_and_iff.mp tests
    obtain ⟨norm,moved⟩ := mem_and_iff.mp rest
    exact ⟨_,_,_,hg,norm,moved⟩

#print axioms inert_parameter_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
