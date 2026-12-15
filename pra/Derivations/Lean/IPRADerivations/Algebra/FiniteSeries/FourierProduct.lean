import IPRADerivations.Algebra.FiniteSeries.FourierOrbit
import IPRADerivations.Algebra.FiniteSeries.MapScalarPowerSeries

/-! # Products of scalar series on a Fourier orbit

At each point use the same scalar sequence times the unit. This makes
the product compatible with a change of generator by a coefficient map. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fourierProductData (f : PTm 2) (q F R S d L t m K a w c y : PTm n) :=
  fourierFactorData q F R S d L t m K a w c
    (scalarPowerSeries f q F R S (coeffUnit q F R S) (succ d) y)
omit [Coefficients] in
ipra_subst fourierProductData [subst_fourierFactorData,subst_scalarPowerSeries,subst_coeffUnit]

def fourierProduct (f : PTm 2) (q F R S Z d L t m K a w c y : PTm n) :=
  orbitProduct fourierFactor q F R S (wordLength d L) m Z
    (fourierProductData f q F R S d L t m K a w c y)
omit [Coefficients] in
ipra_subst fourierProduct [subst_orbitProduct,subst_wordLength,subst_fourierProductData]

theorem map_fourier_product (φ f : PTm 2) (Q D B T q F R S x X Z d L t m K a w c y : PTm n)
    (src : Γ ⊢[PRAAx] coeffUnit Q D zero zero ≐ coeffUnit Q D B T)
    (dst : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S x)
    (scal : Γ ⊢[PRAAx] homNatScale φ Q D q F x)
    (img : Γ ⊢[PRAAx] inst2 φ X x ≐ Z)
    (hm : Γ ⊢[PRAAx] le two m) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] jetMap φ (wordLength d L) x (fourierProduct f Q D B T X d L t m K a w c y) ≐
      fourierProduct f q F R S Z d L t m K a w c y := by
  refine jet_map_orbit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom img ?_
  refine map_fourier_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    src dst hom (hom_nat_scale_at _ _ _ _ _ _ _ scal) hm hc hL ?_
  exact jet_map_scalar_power_series _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hom.andE₂.andE₁

#print axioms map_fourier_product

end LeanProofs.IPRA.Algebra.FiniteSeries
