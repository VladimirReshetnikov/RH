import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricNormalization
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation

/-!
# Compare the geometric moment and a local Taylor coefficient

The discrete geometric step and the fine physical sampling step need
not agree. Use the exact quotient of those steps when changing the
normalization of the same finite-difference buffer.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentJetComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialForwardDifferenceGrid (value)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianPolynomialForwardDifferenceNormalization (coefficient_error inversePower normalized)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerAlgebra (power_product swap_last)
open GaussianRationalPowerDifference (budget)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_power power powerF qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialProductTail (termsBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Change the normalization of the same literal difference buffer. -/
theorem normalized_rescale (V K d h D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] lower d one D) :
    Γ ⊢[PRAAx] normalized V K h ≐ qmul (power (quotient d h) K) (normalized V K d) := by
  let q := quotient d h
  let H := reciprocal h
  let X := reciprocal d
  let F := value V K
  have inv := reciprocal_identity_of_lower d one D (le_refl one) hD hd
  have cancel : Γ ⊢[PRAAx] qmul q X ≐ H :=
    (swap_last d H X).eqTrans
      ((qmul_congr inv (.eqRefl H)).eqTrans (one_mul_canonical H (reciprocal_canonical h)))
  have scaled : Γ ⊢[PRAAx] qmul (power q K) (power X K) ≐ power H K :=
    (power_product q X K).eqSymm.eqTrans (congrAp2 powerF (.eqRefl K) cancel)
  exact (qmul_congr scaled.eqSymm (.eqRefl F)).eqTrans
    (qmul_associative (power q K) (power X K) F)

def scaledMoment (f : PTm 2) (p N K h : PTm n) : PTm n :=
  qmul (power (quotient (qsub (sndT p) qone) h) K)
    (sum (SignedGammaGeometricNormalization.momentBody f) N (pairT p K))

def momentError (N K L W A : PTm n) : PTm n :=
  pw L K*(N*(W*budget (N+N) (N*(N*A)) K))

/-- The ordinary local Taylor coefficient and the original finite power
moment are compared using the same finite buffer. Every input error is
charged at its specified denominator. -/
theorem moment_against_coefficient (f : PTm 2) (p N K C h R L W A B D E J : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hJ : Γ ⊢[PRAAx] le one J) (hR : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h R)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A B)
    (hsmall : Γ ⊢[PRAAx] le (N*A) B)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L one)
    (hWeight : Γ ⊢[PRAAx] termsBounded f N (fstT p) W one)
    (hC : Γ ⊢[PRAAx] length C ≐ succ K)
    (hRows : Γ ⊢[PRAAx] rowBound (SignedGammaGeometricDifferences.samples f p N (succ K) zero)
      (GaussianPolynomialForwardDifferenceGrid.samples C (succ K) GaussianRationalHorner.qzero h)
      (succ K) E J) :
    Γ ⊢[PRAAx] distanceBounded (scaledMoment f p N K h) (natScale (fact K) (entry C zero))
      (momentError N K L W A*J+(pw R K*(pw two K*E))*B) (B*J) := by
  let d := qsub (sndT p) qone
  let V := SignedGammaGeometricDifferences.samples f p N (succ K) zero
  let scale := power (quotient d h) K
  have scalar : Γ ⊢[PRAAx] bounded scale (pw L K) one :=
    bound_congr (.eqRefl scale) (.eqRefl _) (GaussianPolynomialPerturbation.one_power K)
      (bounded_power (quotient d h) L one K (le_refl one) hL)
  have geo := SignedGammaGeometricNormalization.normalized_against_moment f p N K W A B D
    hB hD hu hd hstep hsmall hWeight
  have left : Γ ⊢[PRAAx] distanceBounded (normalized V K h) (scaledMoment f p N K h)
      (momentError N K L W A) B :=
    distance_congr (normalized_rescale V K d h D hD hd).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hB scalar geo)
  have right := coefficient_error V C K GaussianRationalHorner.qzero h R E J hC hR hh hJ hRows
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hB hJ
    (distance_symmetric _ _ _ _ hB left) right

/-- At a fine step with inverse bound S, the local Taylor error has
denominator S^(K+1). After normalization both sources of error have
a common denominator S. -/
theorem fine_step_moment_against_coefficient (f : PTm 2) (p N K C h S L W A D E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h S)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A S)
    (hsmall : Γ ⊢[PRAAx] le (N*A) S)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L one)
    (hWeight : Γ ⊢[PRAAx] termsBounded f N (fstT p) W one)
    (hC : Γ ⊢[PRAAx] length C ≐ succ K)
    (hRows : Γ ⊢[PRAAx] rowBound (SignedGammaGeometricDifferences.samples f p N (succ K) zero)
      (GaussianPolynomialForwardDifferenceGrid.samples C (succ K) GaussianRationalHorner.qzero h)
      (succ K) E (pw S (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (scaledMoment f p N K h) (natScale (fact K) (entry C zero))
      (momentError N K L W A+pw two K*E) S := by
  let J := pw S (succ K)
  let P := pw S K
  let T := pw two K*E
  let M := momentError N K L W A
  have hJ : Γ ⊢[PRAAx] le one J := pw_one_le hS (succ K)
  have compare := moment_against_coefficient f p N K C h S L W A S D E J hS hD hJ hS
    hu hd hh hstep hsmall hL hWeight hC hRows
  have exactBudget : Γ ⊢[PRAAx] (M*J+(P*T)*S)*S ≐ (M+T)*(S*J) := by
    have factor : Γ ⊢[PRAAx] (P*T)*S ≐ T*J :=
      (by ipra_ring : Γ ⊢[PRAAx] (P*T)*S ≐ T*(P*S)).eqTrans
        (congrMul (.eqRefl T) (pw_succ S K).eqSymm)
    exact (congrMul (congrAdd (.eqRefl (M*J)) factor) (.eqRefl S)).eqTrans (by ipra_ring)
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product S J hS hJ)
    hS (le_of_eq_add (d := zero) (exactBudget.eqSymm.eqTrans (add_zero _).eqSymm)) compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentJetComparison
