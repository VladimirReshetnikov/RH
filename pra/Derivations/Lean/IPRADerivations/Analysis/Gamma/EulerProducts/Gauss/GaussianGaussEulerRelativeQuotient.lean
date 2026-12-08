import IPRADerivations.Analysis.Gamma.EulerProducts.Gauss.GaussianGaussEulerFiniteIdentity
import IPRADerivations.Analysis.Gamma.EulerProducts.Gauss.Cutoffs.GaussianGaussEulerFiniteApartness
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Reflection.GaussianGammaReflectionQuotient
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Gauss's exact finite quotient of quotients

Evaluate the two inner quotients by the actual reciprocal of the
appropriate finite Euler Gamma name. The positive reference rows
give a reciprocal clock for the normalized reference quotient.
Cancellation recovers (M2) from the cleared identity at the same
finite cutoff, with no additional apartness hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGaussEulerRelativeQuotient

open_ipra
open ComplexLogarithmRemainder (oneCode scale)
open GaussianBoundedInverseApartness (bounded_inverse_input height)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianExponentialSmallPerturbation (smallSamples)
open GaussianGammaEulerReciprocalInverse (eulerF)
open GaussianGammaFiniteApproximantName (qF qData)
open GaussianGammaGaussDomain (scaledRadius)
open GaussianGammaGaussEulerHeads (cutoff)
open GaussianGammaGaussShiftedProduct (source)
open GaussianGaussEulerFiniteApartness (inverseApartClock euler_apart referenceApartClock reference_input)
open GaussianGaussEulerFiniteIdentity (finiteCutoffs finite_identity)
open GaussianGaussMultiplicationFixedFactors (scaledEulerData unitEulerData power_regular)
open GaussianGaussMultiplicationFixedProducts (shiftedF shiftedData shifted_regular referenceF referenceData)
open GaussianGaussMultiplicationPowerRate (powerF)
open GaussianGaussMultiplicationPowerPerturbation (rowData)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameBounds (U U_positive sample_bound)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNameReciprocal (apart input nameF nameData name_fast product_one product_one_left)
open GaussianNameRingLaws (oneF)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "needed" => GaussianGammaEulerInverseApproximationName.cutoff

abbrev inverseEulerF : PR 2 := nameF eulerF
def unitInverseData (m N : PTm n) : PTm n :=
  nameData (inverseApartClock qF (qData oneCode one (cutoff m N))) (unitEulerData m N)
def scaledInverseData (z R B m d N : PTm n) : PTm n :=
  nameData (inverseApartClock qF (qData (scale m z) B (cutoff m N))) (scaledEulerData z R B m d N)
def refInverseData (m N : PTm n) : PTm n :=
  nameData (referenceApartClock m N) (referenceData m N)

abbrev argumentUF : PR 2 := multiplyF shiftedF inverseEulerF
abbrev referenceUF : PR 2 := multiplyF referenceF inverseEulerF
def argumentUData (z R B m d N : PTm n) : PTm n :=
  multiplyData shiftedF inverseEulerF (shiftedData z R B m d N) (scaledInverseData z R B m d N)
def referenceUData (m N : PTm n) : PTm n :=
  multiplyData referenceF inverseEulerF (referenceData m N) (unitInverseData m N)

abbrev referenceInverseCandidateF : PR 2 := multiplyF (nameF referenceF) eulerF
def referenceInverseCandidateData (m N : PTm n) : PTm n :=
  multiplyData (nameF referenceF) eulerF (refInverseData m N) (unitEulerData m N)

def relativeHeight (m N : PTm n) : PTm n :=
  let x := referenceInverseCandidateData m N
  height referenceUF referenceInverseCandidateF (referenceUData m N) x (U referenceInverseCandidateF x)

abbrev quotientF : PR 2 := multiplyF argumentUF (nameF referenceUF)
def quotientData (z R B m d N : PTm n) : PTm n :=
  multiplyData argumentUF (nameF referenceUF) (argumentUData z R B m d N)
    (nameData (relativeHeight m N) (referenceUData m N))

private theorem bounded_samples (f : PR 2) (x : PTm n) (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] smallSamples f x (U f x) one := by
  ipra_enter with [hs := h] using [subst_pointCN]
  simpa only [smallSamples,Syn.shift,GaussianNameBounds.subst_U,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using sample_bound f (Syn.shift x) (var 0) hs

private theorem unit_source (s m N : PTm n) (hn : Γ ⊢[PRAAx] le (needed s one one one) (cutoff m N)) :
    Γ ⊢[PRAAx] GaussianGammaEulerReciprocalInverse.source oneCode one one one one (cutoff m N) := by
  have h := GaussianGammaNormalization.unit_gamma_source (Γ := Γ) (n := n)
  exact .andI h (GaussianGaussEulerCutoffUniform.cutoff_source s oneCode one one one one _ h hn).andE₂.andE₁

theorem reference_quotient_input (s m N : PTm n)
    (hn : Γ ⊢[PRAAx] le (GaussianGammaGaussReferenceEulerProduct.threshold s m) N)
    (hu : Γ ⊢[PRAAx] le (needed s one one one) (cutoff m N)) :
    Γ ⊢[PRAAx] input referenceUF (relativeHeight m N) (referenceUData m N) := by
  let x := referenceData m N
  let y := unitEulerData m N
  let u := refInverseData m N
  let v := unitInverseData m N
  let c := referenceApartClock m N
  let b := inverseApartClock qF (qData oneCode one (cutoff m N))
  let X := referenceUData m N
  let Y := referenceInverseCandidateData m N
  have src := unit_source s m N hu
  have hx := (reference_input s m N hn).andE₁
  have ax := (reference_input s m N hn).andE₂
  have hy : Γ ⊢[PRAAx] pointCN eulerF y := GaussianGammaEulerReciprocalInverse.euler_regular _ _ _ _ _ _ src
  have ay : Γ ⊢[PRAAx] apart eulerF b y := euler_apart _ _ _ _ _ _ src
  have hx' : Γ ⊢[PRAAx] pointCN (nameF referenceF) u := name_fast referenceF c x hx ax
  have hy' : Γ ⊢[PRAAx] pointCN inverseEulerF v := name_fast eulerF b y hy ay
  have fx : Γ ⊢[PRAAx] pointCN referenceUF X := multiply_fast referenceF inverseEulerF x v hx hy'
  have fy : Γ ⊢[PRAAx] pointCN referenceInverseCandidateF Y := multiply_fast _ _ _ _ hx' hy
  have _h1 := product_one referenceF c x hx ax
  have _h2 := product_one_left eulerF b y hy ay
  have e : Γ ⊢[PRAAx] crossEquivalent (multiplyF referenceUF referenceInverseCandidateF) oneF
      (multiplyData referenceUF referenceInverseCandidateF X Y) X := by
    ipra_name_ring using [referenceUData, referenceInverseCandidateData, refInverseData, unitInverseData]
  exact bounded_inverse_input referenceUF referenceInverseCandidateF X Y (U referenceInverseCandidateF Y) one
    (U_positive _ _) (le_refl one) fx fy (bounded_samples _ _ fy) e

theorem relative_quotient (s z R B m a d N : PTm n)
    (h : Γ ⊢[PRAAx] source z R B m a d) (hn : Γ ⊢[PRAAx] finiteCutoffs s R m a d N) :
    Γ ⊢[PRAAx] crossEquivalent quotientF powerF (quotientData z R B m d N) (rowData z R B m N) := by
  let L := cutoff m N
  let J := inverseEulerF
  let x := shiftedData z R B m d N
  let y := unitEulerData m N
  let u := scaledEulerData z R B m d N
  let v := referenceData m N
  let w := rowData z R B m N
  let iy := unitInverseData m N
  let iu := scaledInverseData z R B m d N
  let Au := argumentUData z R B m d N
  let Ru := referenceUData m N
  have nS := hn.andE₂.andE₁
  have nR := hn.andE₂.andE₂.andE₁
  have nU := hn.andE₂.andE₂.andE₂.andE₁
  have nZ := hn.andE₂.andE₂.andE₂.andE₂
  have hs := h.andE₂
  have uy := unit_source s m N nU
  have uz : Γ ⊢[PRAAx] GaussianGammaEulerReciprocalInverse.source (scale m z) (scaledRadius R m) B a d L :=
    .andI hs (GaussianGaussEulerCutoffUniform.cutoff_source s (scale m z) (scaledRadius R m) B a d L hs nZ).andE₂.andE₁
  have hx := shifted_regular s z R B m a d N h nS
  have hv := (reference_input s m N nR).andE₁
  have hw := power_regular z R B m a d N h hn.andE₁
  have hy : Γ ⊢[PRAAx] pointCN eulerF y := GaussianGammaEulerReciprocalInverse.euler_regular _ _ _ _ _ _ uy
  have hu : Γ ⊢[PRAAx] pointCN eulerF u := GaussianGammaEulerReciprocalInverse.euler_regular _ _ _ _ _ _ uz
  have dy : Γ ⊢[PRAAx] apart eulerF (inverseApartClock qF (qData oneCode one L)) y := euler_apart _ _ _ _ _ _ uy
  have du : Γ ⊢[PRAAx] apart eulerF (inverseApartClock qF (qData (scale m z) B L)) u := euler_apart _ _ _ _ _ _ uz
  have hiy : Γ ⊢[PRAAx] pointCN J iy := name_fast _ _ _ hy dy
  have hiu : Γ ⊢[PRAAx] pointCN J iu := name_fast _ _ _ hu du
  have hAu : Γ ⊢[PRAAx] pointCN argumentUF Au := multiply_fast shiftedF J x iu hx hiu
  have hRu : Γ ⊢[PRAAx] pointCN referenceUF Ru := multiply_fast referenceF J v iy hv hiy
  have _finiteEq : Γ ⊢[PRAAx] crossEquivalent (multiplyF shiftedF eulerF)
      (multiplyF (multiplyF powerF eulerF) referenceF)
      (multiplyData shiftedF eulerF x y)
      (multiplyData (multiplyF powerF eulerF) referenceF (multiplyData powerF eulerF w u) v) :=
    finite_identity s z R B m a d N h hn
  have _hInvY := product_one _ _ _ hy dy
  have _hInvU := product_one _ _ _ hu du
  have uIdentity : Γ ⊢[PRAAx] crossEquivalent (multiplyF referenceUF powerF) argumentUF
      (multiplyData referenceUF powerF Ru w) Au := by
    ipra_name_ring using [argumentUData, referenceUData, unitInverseData, scaledInverseData]
  have hRecip := reference_quotient_input s m N nR nU
  exact cross_symm _ _ _ _ (GaussianGammaReflectionQuotient.divide_cleared referenceUF powerF argumentUF
    Ru w Au (relativeHeight m N) hRu hw hAu hRecip.andE₂ uIdentity)

theorem actual_finite_Gauss_relative_quotient_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    ((source (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⋏
      finiteCutoffs (var 0) (var 2) (var 4) (var 5) (var 6) (var 7)) ⟶
      crossEquivalent quotientF powerF (quotientData (var 1) (var 2) (var 3) (var 4) (var 6) (var 7))
        (rowData (var 1) (var 2) (var 3) (var 4) (var 7))) :=
  closeUniv 8 (.impI (relative_quotient _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.Analysis.GaussianGaussEulerRelativeQuotient
