import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianExactMonicSampleBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructedRootSeparation
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianInitialCoefficientBound

/-! # The actual monic solver separates samples of a Bézout-certified polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation

open_ipra
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianExactMonicSampleBounds (samples samples_length subst_samples radius radius_positive subst_radius)
open GaussianInitialCoefficientBound (initialBound subst_initialBound)
open GaussianRationalHorner (evaluate qmul qadd subst_evaluate subst_qmul subst_qadd)
open GaussianRationalHornerLipschitz (geometric subst_geometric size_prefix)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReconstruction (reconstruct subst_reconstruct)
open GaussianRationalStability (pointsBounded point_bound_at subst_pointsBounded)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianReconstructedRootSeparation (derivativeFloors gapDenominator)
open GaussianSampledRootBezoutFloor (polynomialError derivativeError)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

def bezoutIdentity (C P Q : PTm n) : Fm PTm n := .all
  (qadd (qmul (evaluate (Syn.shift P) (var 0)) (evaluate (Syn.shift C) (var 0)))
    (qmul (evaluate (Syn.shift Q) (var 0)) (derivative (Syn.shift C) (var 0))) ≐ qone)

def sourceRadius (C : PTm n) : PTm n := radius (initialBound C (length C))
def cofactorCap (P R : PTm n) : PTm n := one+initialBound P (length P)*geometric R (length P)
def derivativeDenominator (C Q : PTm n) : PTm n := two*cofactorCap Q (sourceRadius C)
def requiredDenominator (C P Q m : PTm n) : PTm n :=
  let R := sourceRadius C
  two*(cofactorCap Q R*derivativeError m R one+polynomialError m R one*cofactorCap P R)

ipra_subst bezoutIdentity [Syn.subst_shift, Syn.shift_subst, GaussianRationalHornerDerivative.subst_evaluate]
ipra_subst sourceRadius [subst_length]
ipra_subst cofactorCap [subst_length]
ipra_subst derivativeDenominator
ipra_subst requiredDenominator [polynomialError, derivativeError, GaussianRationalHornerLipschitz.subst_weighted]

theorem exact_coefficient_bounds (C : PTm n) : Γ ⊢[PRAAx] coefficientBounds C (initialBound C (length C)) := by
  unfold coefficientBounds GaussianMonicResidualRadius.euclideanCoefficientBounds
  ipra_enter [hi] using [subst_entry, subst_length, subst_bounded, subst_initialBound]
  let C₁ := Syn.shift C
  exact GaussianMonicResidualRadius.bounded_of_l1 _ _
    (GaussianInitialCoefficientBound.coefficient_bound C₁ (length C₁) (var 0) hi)

private theorem cofactor_bound (P R y : PTm n) (hy : Γ ⊢[PRAAx] bounded y R one) :
    Γ ⊢[PRAAx] bounded (evaluate P y) (cofactorCap P R) one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_one (le_add_left _ _)
    (size_prefix P y (initialBound P (length P)) R (length P) (exact_coefficient_bounds P) hy (le_refl _))

theorem derivative_denominator_positive (C Q : PTm n) : Γ ⊢[PRAAx] le one (derivativeDenominator C Q) :=
  GaussianRationalHorner.positive_product _ _ (le_succ_self one) (le_add_right _ _)

theorem exact_sample_radius (C m D : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (hm : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hDegree : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] pointsBounded (samples C m D) (sourceRadius C) one :=
  GaussianExactMonicSampleBounds.samples_radius C m (initialBound C (length C)) D
    (exact_coefficient_bounds C) hC hDegree hD (GaussianExactMonicSampleBounds.samples_coefficient_error C m D hC hm hDegree hD)

theorem exact_sample_derivative_floor (C P Q m D i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (hm : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hDegree : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity C P Q)
    (pay : Γ ⊢[PRAAx] le (requiredDenominator C P Q m) D) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (derivative (reconstruct (samples C m D) m m) (entry (samples C m D) i)) one (derivativeDenominator C Q) := by
  let L := samples C m D
  let y := entry L i
  let R := sourceRadius C
  have hy := point_bound_at L R one i (exact_sample_radius C m D hC hm hDegree hD)
    (lt_congr (.eqRefl _) (samples_length C m D).eqSymm hi)
  have ident : Γ ⊢[PRAAx] qadd (qmul (evaluate P y) (evaluate C y)) (qmul (evaluate Q y) (derivative C y)) ≐ qone := by
    unfold bezoutIdentity at bezout
    ipra_elim bezout at y using [subst_qadd, subst_qmul, subst_evaluate, GaussianRationalHornerDerivative.subst_evaluate, subst_qone]
  exact GaussianSampledRootBezoutFloor.sampled_root_derivative_floor C L m R one D i (evaluate P y) (evaluate Q y)
    (cofactorCap P R) (cofactorCap Q R) hC hi (radius_positive _) hD (le_add_right _ _) hy
    (cofactor_bound P R y hy) (cofactor_bound Q R y hy)
    (GaussianExactMonicSampleBounds.samples_coefficient_error C m D hC hm hDegree hD) ident pay

/-- The same stage-independent gap works at every sufficiently accurate sample
stage, with a denominator computed from the exact original cofactors. -/
theorem exact_sample_separation (C P Q m D : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (hm : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hDegree : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity C P Q)
    (pay : Γ ⊢[PRAAx] le (requiredDenominator C P Q m) D) :
    Γ ⊢[PRAAx] GaussianRationalSeparatedDeflation.separation (samples C m D)
      (gapDenominator m (sourceRadius C) (derivativeDenominator C Q)) := by
  apply GaussianReconstructedRootSeparation.separation_from_derivative_floors _ _ _ _
    (samples_length C m D) (radius_positive _) (derivative_denominator_positive C Q)
    (exact_sample_radius C m D hC hm hDegree hD)
  unfold derivativeFloors
  ipra_enter [hi] with [hC, hm, hDegree, hD, bezout, pay]
    using [subst_length, subst_entry, subst_qone, subst_bezoutIdentity, subst_requiredDenominator, subst_samples,
      subst_reconstruct, subst_derivativeDenominator, GaussianRationalHornerDerivative.subst_evaluate,
      GaussianRationalLowerBounds.subst_lower]
  let sh := fun t : PTm n => Syn.shift t
  exact exact_sample_derivative_floor (sh C) (sh P) (sh Q) (sh m) (sh D) (var 0) hC hm hDegree hD hi bezout pay

end LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation
