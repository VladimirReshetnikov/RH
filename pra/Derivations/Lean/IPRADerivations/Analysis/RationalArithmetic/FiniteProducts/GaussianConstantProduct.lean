import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.BinderTactics

/-!
# Products with a constant Gaussian factor

The body `var 1` selects the parameter at every index. Its finite product
and the Gaussian power have the same initial value and recursion step.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianConstantProduct

open_ipra
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_one subst_naturalPoint)
open GaussianRationalReciprocal (power power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_product_power (q k : PTm n) :
    Γ ⊢[PRAAx] qprod (var 1) k q ≐ power q k :=
  .eqRefl _

theorem natural_power (N m : PTm n) :
    Γ ⊢[PRAAx] power (naturalPoint N) m ≐ naturalPoint (pw N m) := by
  ipra_qfind_at m with
    (power (naturalPoint (Syn.shift N)) (var 0) ≐ naturalPoint (pw (Syn.shift N) (var 0)))
    [subst_power, subst_naturalPoint]
  · ipra_rw [power_zero, pw_zero] using [subst_naturalPoint]
    exact natural_point_one.eqSymm
  · ipra_step [ih] using [subst_power, subst_naturalPoint]
    ipra_rw [power_succ, ih, natural_point_mul, pw_succ] using [subst_naturalPoint]

theorem natural_product (N m : PTm n) :
    Γ ⊢[PRAAx] qprod (var 1) m (naturalPoint N) ≐ naturalPoint (pw N m) :=
  (constant_product_power _ _).eqTrans (natural_power N m)

#print axioms constant_product_power
#print axioms natural_product

end LeanProofs.IPRA.Analysis.GaussianConstantProduct
