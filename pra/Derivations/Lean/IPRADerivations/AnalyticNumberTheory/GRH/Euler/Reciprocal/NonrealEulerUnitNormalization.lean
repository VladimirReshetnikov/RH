import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision

/-! A closed-disk normalization of an actual rational Gaussian sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerUnitNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner
  (ofGaussian represents represents_congr ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded bounded_to_cleared bounded_of_cleared qsub qsub_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale)
open ComplexLogarithmRemainder (normSq normSq_scale scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact numerator of qD/(D+A), with D positive. -/
def numerator (q D : PTm n) : PTm n := scale D (rawGaussian q)

/-- The exact denominator used by the normalization. -/
def denominator (q A D : PTm n) : PTm n := (D+A)*rawDen q

def normalized (q A D : PTm n) : PTm n := ofGaussian (numerator q D) (denominator q A D)

theorem denominator_positive (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (denominator q A D) :=
  positive_product _ _ (le_trans hD (le_add_right D A)) (raw_den_positive q)

private theorem cleared (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded q (D+A) D) :
    Γ ⊢[PRAAx] le ((D*D)*normSq (rawGaussian q)) (denominator q A D*denominator q A D) :=
  le_congr (.eqRefl _) (by unfold denominator; ipra_ring)
    (bounded_to_cleared _ _ _ _ _ (raw_den_positive q) hD (raw_represents q) h)

/-- The chosen normalized sample lies in the closed disk in its literal
Gaussian numerator and denominator coordinates. -/
theorem normalized_cleared (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded q (D+A) D) :
    Γ ⊢[PRAAx] le (normSq (numerator q D)) (denominator q A D*denominator q A D) :=
  le_congr (normSq_scale D (rawGaussian q)).eqSymm (.eqRefl _) (cleared q A D hD h)

/-- The exact scaling to the closed disk moves the sample by at most
the entire original radius excess A/D. -/
theorem normalization_error (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded q (D+A) D) :
    Γ ⊢[PRAAx] distanceBounded q (normalized q A D) A D := by
  let v := rawGaussian q
  let E := denominator q A D
  let z := normalized q A D
  have hE := denominator_positive q A D hD
  have qr : Γ ⊢[PRAAx] represents q (scale (D+A) v) E :=
    rescale_to q v (rawDen q) (D+A) E (raw_represents q) (mul_comm _ _)
  have zr : Γ ⊢[PRAAx] represents z (scale D v) E := ofGaussian_represents _ _ hE
  have rep := qsub_represents q z _ _ E hE qr zr
  have rep' : Γ ⊢[PRAAx] represents (qsub q z) (scale A v) E := represents_congr (.eqRefl _) (by
    apply equal_of_values <;> simp only [re_sub,im_sub,re_scale,im_scale,Q.mk_add,map_add] <;> ring)
    (.eqRefl _) rep
  have coeff := mul_le_mul_left (A*A) (cleared q A D hD h)
  have pay : Γ ⊢[PRAAx] le ((D*D)*normSq (scale A v)) ((A*A)*(E*E)) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] (A*A)*((D*D)*normSq v) ≐ (D*D)*(A*A*normSq v)).eqTrans
      (congrMul (.eqRefl _) (normSq_scale A v).eqSymm)) (.eqRefl _) coeff
  exact bounded_of_cleared _ _ _ _ _ hE hD rep' pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerUnitNormalization
