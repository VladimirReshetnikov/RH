import IPRADerivations.Algebra.FiniteSeries.EulerTaylor
import IPRADerivations.Algebra.FiniteSeries.TaylorProduct
import IPRADerivations.Algebra.FiniteSeries.LogEuler

/-! # A logarithmic derivative from Taylor coefficients

The relation (i+1) fᵢ₊₁ = c (f*g)ᵢ on the first d rows suffices
for the Euler equation of f(Z) through degree d. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def taylorLogRows (f g : PTm 2) (q F R S d x y c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    coeffScale (Syn.shift q) (Syn.shift F) (succ (var 0)) (inst2 f (succ (var 0)) (Syn.shift x)) ≐
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift c)
        (cauchy f g (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift x) (Syn.shift y) (var 0)))
omit [Coefficients] in
ipra_subst taylorLogRows [subst_coeffScale,subst_inst2,subst_cauchy,Syn.subst_shift,Syn.shift_subst]

variable [ModularCoefficients]

theorem log_euler_taylor (f g : PTm 2) (q F R S d L Z x y c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L Z)
    (low : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) Z (wordBlock d L))
    (rows : Γ ⊢[PRAAx] taylorLogRows f g q F R S d x y c) :
    let N := wordLength d L
    Γ ⊢[PRAAx] logEuler q F R S d L (taylorAt f q F R S N (succ d) Z x)
      (jetMul q F R S N (taylorAt g q F R S N (succ d) Z y) (jetScale q F N c Z)) := by
  have prod := taylor_product f g q F R S (wordLength d L) d Z x y (wordBlock d L)
    hq hF hR low (le_refl _)
  refine Prf.eqTrans ?_ (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR)
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ prod.eqSymm (.eqRefl _))
  refine euler_taylor_at _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hZ linear low ?_
  unfold taylorLogRows at rows
  ipra_enter [hi] using [subst_productData]
  exact (rows.allOpen.wk.impE hi).eqTrans (scalar_right_congr _ _ _
    (product_at f g _ _ _ _ _ _ _).eqSymm)

#print axioms log_euler_taylor

end LeanProofs.IPRA.Algebra.FiniteSeries
