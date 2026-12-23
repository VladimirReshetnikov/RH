import IPRADerivations.Algebra.DividedPowers.PackedCurveTwist
import IPRADerivations.Algebra.FiniteSeries.InverseNormMap
import IPRADerivations.Algebra.FiniteSeries.IdentityRetraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerParameterSeries
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # The inert twist from an extension of the parameter ring

Test the twist in a small extension before mapping to the Fourier
tower. Once its parameter maps to the tower parameter, polynomial
evaluation carries both curve constants to the required values.
The identity on the target supplies the two split maps. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (packed_curve_twist_map)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Coefficients
open Primes (prime)

variable {M : PRAModel} {x : M.V}

def inertParameterTwist (Ω : Set (Fm PTm 1)) (p k D d a h J r t X : PTm 1) : Prop :=
  let b := packedEvalData (pw p k) J r t X D
  ∃ Z g V : PTm 1, neg (dvd p g) ∈ Ω ∧ inverseNormResidue p k J r t Z g V ∈ Ω ∧
    integralTwist p k J r t d two (coeffLift p k J r t Z) g
      (curveSeries p k J r t X d (inst2 packedEvalBody a b) (inst2 packedEvalBody h b)) ∈ Ω

theorem inert_series_test_of_parameter (φ : PTm 2)
    (p k D d a h J r t X F R S Y z : PTm 1)
    (hp : prime p ∈ theory M x) (hk : le d k ∈ theory M x)
    (hq : le two (pw p k) ∈ theory M x)
    (hJ : le one J ∈ theory M x) (hr : lt r (pw (pw p k) J) ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p k) F) ∈ theory M x)
    (hom : coeffHom φ (pw p k) J r t (pw p k) F R S z ∈ theory M x)
    (image : (inst2 φ X z ≐ Y) ∈ theory M x)
    (test : inertParameterTwist (theory M x) p k D d a h J r t X) :
    let y := packedEvalData (pw p k) F R S Y D
    seriesTest .inert (theory M x) p k F R S d
      (curveSeries p k F R S Y d (inst2 packedEvalBody a y) (inst2 packedEvalBody h y)) := by
  intro y
  let : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  obtain ⟨Z,g,V,hg,inv,twist⟩ := test
  refine ⟨var 0,var 0,F,R,S,zero,zero,inst2 φ Z z,g,inst2 φ V z,?_,hg,?_,?_⟩
  · ipra_derive [hF,hR]
    exact (identity_split_linear _ _ _ _ _ _ hF hR).andE₁
  · ipra_derive [hq,hJ,hr,hF,hR,hom,inv]
    exact inverse_norm_residue_map φ p k J r t F R S z Z g V hq hJ hr hF hR hom inv
  · ipra_derive [hp,hk,hq,hJ,hr,hF,hR,hom,image,twist]
    have moved := packed_curve_twist_map φ p k J r t F R S z X Y D d Z g a h
      hp hk hq hJ hr hF hR hom image twist
    exact integral_twist_congr p k F R S d two g (.eqRefl _)
      (jet_map_identity_sequence _ (succ d) zero _).eqSymm moved

#print axioms inert_series_test_of_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
