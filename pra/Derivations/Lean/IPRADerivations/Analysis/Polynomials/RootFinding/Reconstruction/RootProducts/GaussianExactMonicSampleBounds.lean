import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianSampledRootBezoutFloor
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicApplications
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormEntries
import IPRADerivations.Core.BinderTactics

/-! # Uniform bounds on the actual samples of an exact monic polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds

open_ipra
open GaussianMonicApplications (rootList subst_rootList)
open GaussianRationalAllCoefficientPerturbation (coefficientErrors coefficient_error_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalReconstruction (reconstruct reconstruct_length subst_reconstruct)
open GaussianRationalStability (pointsBounded)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianSampledRootBezoutFloor (polynomialError)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

def samples (C m D : PTm n) : PTm n := rootList C m one D
def radius (A : PTm n) : PTm n := one+A+two

ipra_subst samples
ipra_subst radius

theorem samples_length (C m D : PTm n) : Γ ⊢[PRAAx] length (samples C m D) ≐ m :=
  GaussianMonicApplications.rootList_length C m one D

theorem samples_coefficient_error (C m D : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (hm : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hDegree : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] coefficientErrors (reconstruct (samples C m D) m m) C m one D := by
  unfold coefficientErrors
  ipra_enter [hi] with [hC, hm, hDegree, hD] using [subst_entry, subst_length, subst_qone]
  let sh := fun t : PTm n => Syn.shift t
  have e := GaussianCoefficientNormEntries.approximate_factorization_entries GaussianMonicRD.step
    (sh C) (sh m) one (sh D) (var 0) GaussianMonicRD.monic_rd hC hm hDegree (le_refl one) hD hi
  exact distance_symmetric _ _ _ _ hD e

theorem radius_positive (A : PTm n) : Γ ⊢[PRAAx] le one (radius A) :=
  le_trans (le_add_right one A) (le_add_right _ _)

/-- The exact sample accuracy is at most one in each coefficient,
so the reconstructed monic polynomial gives one common root radius. -/
theorem samples_radius (C m A D : PTm n)
    (hC : Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds C A)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ m) (hDegree : Γ ⊢[PRAAx] le one m)
    (hD : Γ ⊢[PRAAx] le one D)
    (errors : Γ ⊢[PRAAx] coefficientErrors (reconstruct (samples C m D) m m) C m one D) :
    Γ ⊢[PRAAx] pointsBounded (samples C m D) (radius A) one := by
  let L := samples C m D
  let P := reconstruct L m m
  have coeff : Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds P (one+A) := by
    unfold GaussianEuclideanResidualRadius.coefficientBounds GaussianMonicResidualRadius.euclideanCoefficientBounds
    ipra_enter [hi] with [hC, hlen, hD, errors]
      using [P, L, subst_reconstruct, subst_samples, subst_entry, subst_length, subst_bounded,
        GaussianEuclideanResidualRadius.subst_coefficientBounds, GaussianRationalAllCoefficientPerturbation.subst_coefficientErrors]
    let sh := fun t : PTm n => Syn.shift t
    let L₁ := samples (sh C) (sh m) (sh D)
    let P₁ := reconstruct L₁ (sh m) (sh m)
    have idx : _ ⊢[PRAAx] le (var 0) (sh m) :=
      (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) (reconstruct_length L₁ (sh m) (sh m)) hi)
    have c := GaussianEuclideanResidualRadius.coefficient_at (sh C) (sh A) (var 0) hC
      (lt_congr (.eqRefl _) hlen.eqSymm (Order.succ_le_succ idx))
    have e := coefficient_error_at P₁ (sh C) (sh m) one (sh D) (var 0) errors idx
    exact norm_from_distance_same (le_refl one)
      (distance_radius_mono _ _ one _ one one hD (le_refl one)
        (le_congr (by ipra_ring) (by ipra_ring) hD) e) c
  unfold pointsBounded
  ipra_enter [hi] with [hDegree, coeff]
    using [L, P, subst_samples, subst_radius, subst_reconstruct, subst_entry, subst_length, subst_bounded,
      GaussianEuclideanResidualRadius.subst_coefficientBounds]
  let sh := fun t : PTm n => Syn.shift t
  let L₁ := samples (sh C) (sh m) (sh D)
  exact GaussianReconstructionRoots.listed_radius L₁ (sh m) (one+sh A) (var 0) hDegree
    (le_add_right one (sh A)) coeff (lt_congr (.eqRefl _) (samples_length (sh C) (sh m) (sh D)) hi)

/-- Every actual returned point has the original polynomial residual at the
same denominator used to compute the list. -/
theorem sample_residual (C m A D i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hy : Γ ⊢[PRAAx] bounded (entry (samples C m D) i) (radius A) one)
    (errors : Γ ⊢[PRAAx] coefficientErrors (reconstruct (samples C m D) m m) C m one D) :
    Γ ⊢[PRAAx] bounded (evaluate C (entry (samples C m D) i)) (polynomialError m (radius A) one) D := by
  let L := samples C m D
  let y := entry L i
  have v := GaussianRationalAllCoefficientPerturbation.evaluation_bound (reconstruct L m m) C y m
    (radius A) one D (reconstruct_length L m m) hC (radius_positive A) hD errors hy
  have root := GaussianReconstructionRoots.listed_root_zero L m i hi
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp
    (distance_congr (.eqRefl _) root (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hD v))

end LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds
