import IPRADerivations.Analysis.Names.GoldenRatio.GaussianNamedGoldenRatioUniqueness
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Recurrence.GaussianNamedGammaHalfShift
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The positive golden-ratio equation in product form

The original named equations (z(z-1)=1) and (z²=z+1) are
equivalent by the named ring laws. On certified positive real names
they characterize the same independent golden-ratio name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedGoldenRatioProduct

open_ipra
open GaussianNameArithmetic (addF addData multiplyF multiplyData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedGoldenRatio (onePoint)
open GaussianNamedGoldenRatioUniqueness (quadratic)
open GaussianRationalHorner (qzero)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (qsub)
open GaussianEuclideanDistanceName (pointCN)
open ComplexLogarithmRemainder (scale oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minusOne : PTm n := qsub qzero qone
def minusF (f : PR 2) : PR 2 := addF f constantF
def minusData (x : PTm n) : PTm n := addData x minusOne
def productF (f : PR 2) : PR 2 := multiplyF f (minusF f)
def productData (f : PR 2) (x : PTm n) : PTm n := multiplyData f (minusF f) x (minusData x)
def equation (f : PR 2) (x : PTm n) : Fm PTm n :=
  crossEquivalent (productF f) constantF (productData f x) qone

private theorem one_eq : Γ ⊢[PRAAx] (onePoint : PTm n) ≐ qone := by
  exact GaussianRationalHorner.canonical_unique _ _ (scale one oneCode) one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _))
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)) (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (GaussianRationalReciprocal.qone_represents_scaled one)

theorem rearranged (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) (addF (productF f) f)
      (multiplyData f f x x) (addData (productData f x) x) := by
  ipra_name_ring using [productF, productData, minusF, minusData, minusOne]

theorem product_implies_quadratic (f : PR 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (he : Γ ⊢[PRAAx] equation f x) : Γ ⊢[PRAAx] quadratic f x := by
  have _hr := rearranged f x hf
  have _h1 := one_eq (Γ := Γ)
  ipra_name_ring using [quadratic, equation]

theorem quadratic_implies_product (f : PR 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (he : Γ ⊢[PRAAx] quadratic f x) : Γ ⊢[PRAAx] equation f x := by
  have _hr := rearranged f x hf
  have _h1 := one_eq (Γ := Γ)
  ipra_name_ring using [quadratic, equation]

theorem actual_named_golden_ratio_product_closed (f : PR 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (pointCN f (var 0) ⟶ Fm.iff (equation f (var 0)) (quadratic f (var 0))) :=
  closeUniv 1 (.impI (Prf.iffI (.impI (product_implies_quadratic f _ Prf.hyp1 Prf.hyp0))
    (.impI (quadratic_implies_product f _ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianNamedGoldenRatioProduct
