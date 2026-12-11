import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationTail
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCofinalTransform

/-! The actual rational Gaussian Fourier model has a frequency tail
bounded uniformly in its spatial cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierModeDecay

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPeriodizationTail (node_decay)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one bounded_product_one_left)
open MetricTactics (bounded_sum_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def referenceCap (c d : PTm n) : PTm n :=
  two*GaussianNameBounds.U GaussianEvenMomentIntegral.nameF (GaussianEvenMomentIntegral.data zero c d)

theorem reference_bound (r c d : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (initialReference r c d) (referenceCap c d) one := by
  have half := GaussianNameBounds.sample_bound (Γ := Γ) GaussianEvenMomentIntegral.nameF
    (GaussianEvenMomentIntegral.data zero c d) r (GaussianEvenMomentIntegral.name_regular zero c d hc hd)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by unfold referenceCap; ipra_ring) (.eqRefl _)
    (bounded_sum_same (le_refl _) half half)

theorem fourier_norm (p e b j c d z A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] bounded (gaussian p (e*j) b c d z) (A*two) one := by
  have h4 : Γ ⊢[PRAAx] le one (num 4*c) := positive_product _ _ (by ipra_le 3) hc
  have h := positive_product (Γ := Γ) (num 4*c) (b*b) h4 (positive_product _ _ hb hb)
  exact bounded_product_one amplitude (observation_bound p (d*((e*j)*(e*j))) ((num 4*c)*(b*b)) h)

/-- Once the shared clock funds the retained frequency horizon, each
positive mode has the required reciprocal-square bound. -/
theorem fourier_inverse_square (p e b j J c d z A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le one j) (within : Γ ⊢[PRAAx] le j J)
    (hour : Γ ⊢[PRAAx] le (two*d*(J*J)) (unit p))
    (amplitude : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] bounded (gaussian p (e*j) b c d z) (num 8*c*A) (d*(j*j)) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4*c) := positive_product _ _ (by ipra_le 3) hc
  have atLeast : Γ ⊢[PRAAx] le (j*b) (e*j) :=
    le_congr (.eqRefl _) (mul_comm j e) (mul_le_mul_left j he)
  have read := node_decay p (e*j) b d (num 4*c) j J hb hd h4 hj atLeast within hour
  have den := positive_product (Γ := Γ) d (j*j) hd (positive_product _ _ hj hj)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_product_one_left den amplitude read)

#print axioms reference_bound
#print axioms fourier_inverse_square

end LeanProofs.IPRA.Analysis.GaussianFourierModeDecay
