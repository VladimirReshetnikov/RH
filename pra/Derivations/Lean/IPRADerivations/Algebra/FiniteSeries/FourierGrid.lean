import IPRADerivations.Algebra.FiniteSeries.FourierStrides
import IPRADerivations.Algebra.FiniteSeries.OrbitProductTrace

/-! # Transport the product over all copies of a Fourier matrix

The source generator can map to any nonidentity power of the target
root of prime period. The corresponding permutation acts on every
copy separately and leaves the complete product unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fourierGrid (f : PTm 2) (q F R S Z d L t m K a w y : PTm n) :=
  let M := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
  let A := scalarPowerSeries f q F R S (coeffUnit q F R S) (succ d) y
  matrixProduct q F R S d L (w*m) M A
omit [Coefficients] in
ipra_subst fourierGrid [subst_matrixProduct,subst_copyMatrix,subst_fourierTable,subst_scalarPowerSeries,
  subst_coeffUnit]

theorem map_fourier_grid (φ f : PTm 2) (Q D B T q F R S x X Z d L t m K a w y h : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] lt B (pw Q D))
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (src : Γ ⊢[PRAAx] coeffUnit Q D zero zero ≐ coeffUnit Q D B T)
    (dst : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S x)
    (scal : Γ ⊢[PRAAx] homNatScale φ Q D q F x)
    (img : Γ ⊢[PRAAx] inst2 φ X x ≐ coeffPower q F R S Z h)
    (hm : Γ ⊢[PRAAx] prime m) (hh : Γ ⊢[PRAAx] le one h) (ltm : Γ ⊢[PRAAx] lt h m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] jetMap φ (wordLength d L) x (fourierGrid f Q D B T X d L t m K a w y) ≐
      fourierGrid f q F R S Z d L t m K a w y := by
  refine (jet_map_congr _ _ _ (form_product_strides _ _ _ _ _ _ _ _ _ _ _ hQ hD hB)).eqTrans ?_
  refine Prf.eqTrans ?_ (form_product_strides _ _ _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine jet_map_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hc] with [hQ,hD,hB,hq,hF,hR,src,dst,hom,scal,img,hm,hh,ltm,root,hL] using
    [subst_formStrideData,subst_formData,subst_fourierTable,subst_copyMatrix,subst_scalarPowerSeries,
     subst_coeffUnit,subst_coeffPower,subst_coeffHom,subst_homNatScale,subst_inst2,subst_prime,pw]
  refine (jet_map_congr _ _ _ (fourier_product_stride _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hQ hD hB hm.andE₁ hc hL (matrix_body_rows _ _ _ _ _ _ _))).eqTrans ?_
  refine (map_fourier_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    src dst hom scal img hm.andE₁ hc hL).eqTrans ?_
  refine (orbit_product_prime _ _ _ _ _ _ _ _ _ _ hq hF hR hm hh ltm root).eqTrans ?_
  exact (fourier_product_stride _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq hF hR hm.andE₁ hc hL (matrix_body_rows _ _ _ _ _ _ _)).eqSymm

#print axioms map_fourier_grid

end LeanProofs.IPRA.Algebra.FiniteSeries
