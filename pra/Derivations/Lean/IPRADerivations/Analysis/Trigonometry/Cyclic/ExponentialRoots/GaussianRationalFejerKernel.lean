import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalOrbitMoments

/-! The actual finite Fejér kernel on a rational complex point. Its
nonnegativity and concentration bound use the exact squared norm of
the existing finite geometric sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFejerKernel

open_ipra
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (positive_product scalar_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qnormSq qnormSq_represents qsub bounded_to_cleared comparison_of_cleared)
open GaussianRationalOrbitMoments (powerSum power_sum_bound)
open GaussianRationalReciprocal (power qone)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply represents)
open RationalRepresentations (represents_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalizedSquare (S M : PTm n) : PTm n := multiply (fraction one M) (qnormSq S)
def kernel (z M : PTm n) : PTm n := normalizedSquare (powerSum z M) M

private theorem normalized_square_represents (S M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    let E := rawDen S
    Γ ⊢[PRAAx] represents (normalizedSquare S M) (ZT.ofNat (normSq (rawGaussian S))) (M*(E*E)) := by
  intro E
  have norm := qnormSq_represents (Γ := Γ) S (rawGaussian S) E (raw_den_positive S) (raw_represents S)
  apply scalar_congr (.eqRefl _) ?_ (.eqRefl _) (represents_multiply _ _ _ _ _ _ (fraction_represents one M hM) norm)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one, _root_.one_mul]

/-- The finite kernel contributes a nonnegative scalar weight at each point. -/
theorem normalized_square_nonnegative (S M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rationalLE (fraction zero one) (normalizedSquare S M) := by
  let E := rawDen S
  have hE := raw_den_positive (Γ := Γ) S
  have hME := positive_product (Γ := Γ) M (E*E) hM (positive_product _ _ hE hE)
  exact comparison_of_cleared _ _ _ _ _ _ (le_refl one) hME (fraction_represents zero one (le_refl one))
    (normalized_square_represents S M hM) (le_congr (mul_zero _).eqSymm (Common.mul_one_right _).eqSymm (zero_le _))

theorem kernel_nonnegative (z M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rationalLE (fraction zero one) (kernel z M) :=
  normalized_square_nonnegative (powerSum z M) M hM

/-- Normalize the squared norm of an actual finite observation. -/
theorem normalized_square_bound (S M A D : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] bounded S A D) :
    Γ ⊢[PRAAx] rationalLE (normalizedSquare S M) (fraction (A*A) (M*(D*D))) := by
  let E := rawDen S
  let a := rawGaussian S
  have hE := raw_den_positive (Γ := Γ) S
  have hME := positive_product (Γ := Γ) M (E*E) hM (positive_product _ _ hE hE)
  have hMD := positive_product (Γ := Γ) M (D*D) hM (positive_product _ _ hD hD)
  have clear := bounded_to_cleared S a E A D hE hD (raw_represents S) size
  have scaled := mul_le_mul_right M clear
  exact comparison_of_cleared _ _ _ _ _ _ hME hMD (normalized_square_represents S M hM) (fraction_represents _ _ hMD)
    (le_congr (by ipra_ring) (by ipra_ring) scaled)

/-- A one-step separation and a bounded wrap defect give the actual
Fejér weight an explicit inverse-length bound. -/
theorem kernel_far_bound (z M A D B : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (apart : Γ ⊢[PRAAx] lower (qsub z qone) one B)
    (wrap : Γ ⊢[PRAAx] bounded (qsub (power z M) qone) A D) :
    Γ ⊢[PRAAx] rationalLE (kernel z M) (fraction ((A*B)*(A*B)) (M*(D*D))) :=
  normalized_square_bound (powerSum z M) M (A*B) D hM hD (power_sum_bound z M A D B hD hB apart wrap)

#print axioms kernel_nonnegative
#print axioms kernel_far_bound

end LeanProofs.IPRA.Analysis.GaussianRationalFejerKernel
