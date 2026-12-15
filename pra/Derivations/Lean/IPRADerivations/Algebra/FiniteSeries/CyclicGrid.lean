import IPRADerivations.Algebra.FiniteSeries.CyclicPoint
import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial
import IPRADerivations.Algebra.FiniteSeries.FourierGrid

/-! # Recover the full Fourier matrix product from a single cyclic table

Every unit exponent gives the same product, for arbitrary period.
For prime period the normalized trace recovers the product after
combining every copy, including an empty family. -/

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
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_inverse_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicGrid (f : PTm 2) (q d L t m K a w y : PTm n) :=
  fourierGrid f q m (weightedRoot q one one) zero (MonicBasis.basis q m one) d L t m K a w y
omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] in
ipra_subst cyclicGrid [subst_fourierGrid,subst_weightedRoot,MonicBasis.subst_basis]

theorem cyclic_grid_image (f : PTm 2) (q F R S Z d L t m K a w y h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) {v : PTm n} (inv : Γ ⊢[PRAAx] rem (h*v) m ≐ one)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L) (cyclicPoint q F R S Z m h)
      (cyclicGrid f q d L t m K a w y) ≐ fourierGrid f q F R S Z d L t m K a w y := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hm
  have bound := weighted_root_lt q one m one pos base
  exact map_fourier_grid packedEvalBody f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq base bound hq hF hR (monic_same_unit _ _ _ _ hq base bound) (monic_same_unit _ _ _ _ hq hF hR)
    (cyclic_hom q F R S Z m h hq hF hR hm root) (monic_eval_scales _ _ _ _ _ _ pos)
    (cyclic_generator q F R S Z m h hq hF hR hm) hm inv root hL

theorem cyclic_grid_scalar (f : PTm 2) (q F R S Z d L t b K a w y u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime (succ b)) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ b))
    (inv : Γ ⊢[PRAAx] rem (b*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierGrid f q F R S Z d L t (succ b) K a w y) i ≐
      coeffScale q F (traceScalar q b u (entry (cyclicGrid f q d L t (succ b) K a w y) i))
        (coeffUnit q F R S) := by
  refine jet_product_trace _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hz inv hi ?_
  have root := hz.andE₁
  ipra_enter [hh] with [hq,hF,hR,hm,hL,root] using
    [subst_wordLength,subst_cyclicGrid,subst_tripleData,subst_formData,subst_fourierTable,
     subst_copyMatrix,subst_scalarPowerSeries,subst_coeffPower,subst_coeffUnit,subst_prime,pw]
  exact cyclic_grid_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm.andE₁
    (prime_inverse_of_lt hm (Common.one_le_succ _) (Common.succ_le_succ hh)) root hL

#print axioms cyclic_grid_image
#print axioms cyclic_grid_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
