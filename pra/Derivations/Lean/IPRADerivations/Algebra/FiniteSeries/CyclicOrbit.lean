import IPRADerivations.Algebra.FiniteSeries.CyclicPoint
import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial
import IPRADerivations.Algebra.FiniteSeries.FourierProduct
import IPRADerivations.Algebra.FiniteSeries.OrbitProductTrace

/-! # A single cyclic table for the product of all Fourier rows in one copy

Compute the product in the packet with relation X^m = 1. Each evaluation
at a power of Z gives a product over the corresponding orbit. For prime m
the nonidentity powers reindex the orbit and hence give a common value.
The trace recovers each scalar coefficient when m−1 is invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicProduct (f : PTm 2) (q d L t m K a w c y : PTm n) :=
  fourierProduct f q m (weightedRoot q one one) zero (MonicBasis.basis q m one) d L t m K a w c y
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] in
ipra_subst cyclicProduct [subst_fourierProduct,subst_weightedRoot,MonicBasis.subst_basis]

theorem cyclic_product_image (f : PTm 2) (q F R S Z d L t m K a w c y h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L) (cyclicPoint q F R S Z m h)
      (cyclicProduct f q d L t m K a w c y) ≐
      fourierProduct f q F R S (coeffPower q F R S Z h) d L t m K a w c y := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hm
  have bound := weighted_root_lt q one m one pos base
  exact map_fourier_product packedEvalBody f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (monic_same_unit _ _ _ _ hq base bound) (monic_same_unit _ _ _ _ hq hF hR)
    (cyclic_hom q F R S Z m h hq hF hR hm root) (monic_eval_scales _ _ _ _ _ _ pos)
    (cyclic_generator q F R S Z m h hq hF hR hm) hm hc hL

theorem cyclic_fourier_product (f : PTm 2) (q F R S Z d L t b K a w c y u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime (succ b)) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ b))
    (inv : Γ ⊢[PRAAx] rem (b*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierProduct f q F R S Z d L t (succ b) K a w c y) i ≐
      coeffScale q F (traceScalar q b u (entry (cyclicProduct f q d L t (succ b) K a w c y) i))
        (coeffUnit q F R S) := by
  refine orbit_product_descent fourierFactor _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm hz inv hi ?_
  have root := hz.andE₁
  have size := hm.andE₁
  unfold orbitImages
  ipra_enter [_hh] with [hq,hF,hR,size,hc,hL,root] using
    [subst_wordLength,subst_cyclicProduct,subst_fourierProductData,subst_coeffPower,subst_coeffUnit,pw]
  exact cyclic_product_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR size hc hL root

#print axioms cyclic_product_image
#print axioms cyclic_fourier_product

end LeanProofs.IPRA.Algebra.FiniteSeries
