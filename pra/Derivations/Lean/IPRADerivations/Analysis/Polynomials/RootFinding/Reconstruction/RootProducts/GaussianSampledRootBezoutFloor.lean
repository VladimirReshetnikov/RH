import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructedDerivativeBezout
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivativePerturbation

/-! # Transfer the original Bézout identity to a sampled root derivative -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSampledRootBezoutFloor

open_ipra
open GaussianRationalAllCoefficientPerturbation (coefficientErrors evaluation_bound)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qzero qadd qmul horner_canonical)
open GaussianRationalHornerLipschitz (weighted)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (reconstruct reconstruct_length qsub_zero_right)
open GaussianRationalSyntheticDivision (qone)
open GaussianReconstructedDerivativeBezout (derivative_floor_from_bezout)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

def polynomialError (m R A : PTm n) : PTm n := succ m*pw R m*A
def derivativeError (m R A : PTm n) : PTm n := A*weighted R (succ m)

/-- The derivative floor uses the original coefficient error budget,
the exact original Bézout identity, and the literal listed root. -/
theorem sampled_root_derivative_floor (C L m R A D i a b U V : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hR : Γ ⊢[PRAAx] le one R)
    (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] le one V)
    (hy : Γ ⊢[PRAAx] bounded (entry L i) R one)
    (ha : Γ ⊢[PRAAx] bounded a U one) (hb : Γ ⊢[PRAAx] bounded b V one)
    (errors : Γ ⊢[PRAAx] coefficientErrors (reconstruct L m m) C m A D)
    (bezout : Γ ⊢[PRAAx] qadd (qmul a (evaluate C (entry L i))) (qmul b (derivative C (entry L i))) ≐ qone)
    (pay : Γ ⊢[PRAAx] le (two*(V*derivativeError m R A+polynomialError m R A*U)) D) :
    Γ ⊢[PRAAx] lower (derivative (reconstruct L m m) (entry L i)) one (two*V) := by
  let P := reconstruct L m m
  let y := entry L i
  have hP := reconstruct_length (Γ := Γ) L m m
  have hzero := GaussianReconstructionRoots.listed_root_zero L m i hi
  have value := evaluation_bound P C y m R A D hP hC hR hD errors hy
  have valueZero := distance_congr (.eqRefl _) hzero (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD value)
  have floorValue : Γ ⊢[PRAAx] bounded (evaluate C y) (polynomialError m R A) D :=
    bound_congr (qsub_zero_right _ (horner_canonical _ _ _)) (.eqRefl _) (.eqRefl _) valueZero
  have diff := GaussianRationalHornerDerivativePerturbation.derivative_coefficient_error P C y m R A D hP hC hD hy errors
  exact derivative_floor_from_bezout a b (evaluate C y) (derivative C y) (derivative P y) U V
    (polynomialError m R A) (derivativeError m R A) D hD hV ha hb floorValue diff bezout pay

end LeanProofs.IPRA.Analysis.GaussianSampledRootBezoutFloor
