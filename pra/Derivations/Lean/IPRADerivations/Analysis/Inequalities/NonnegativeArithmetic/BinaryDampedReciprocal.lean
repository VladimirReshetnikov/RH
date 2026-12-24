import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryLengthProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricReciprocal

/-! # Binary damping of reciprocal weights

The weight of x is t^β(x)/x with t = mD/(mD+1) and β(x) the least k
with x^D ≤ 2^k. Multiplying two weights incurs an error at most 1/(Dxy).
For D = 2^V the same error budget covers dropping the entire product
once xy reaches the cutoff 2^(mV). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b m D V x y : PTm n}

def damped (m D x : PTm n) := geometric (m*D) (beta D x) x

ipra_subst damped [subst_geometric, subst_beta]

theorem damped_bounds (m D : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] rationalLE (fraction zero one) (damped m D x) ⋏
      rationalLE (damped m D x) (fraction one x) := by
  have den := Common.one_le_mul _ _ hx (pw_one_le (Common.one_le_succ (m*D)) (beta D x))
  refine .andI (fraction_order _ _ _ _ (le_refl one) den ?_) (fraction_order _ _ _ _ den hx ?_)
  · exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (.eqRefl _) (one_mul _).eqSymm
      (mul_le_mul_left x (pw_le_pw (beta D x) (le_succ_self (m*D))))

theorem product_close (hm : Γ ⊢[PRAAx] le two m) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y) :
    let p := multiply (damped m D x) (damped m D y)
    Γ ⊢[PRAAx] rationalLE p (damped m D (x*y)) ⋏
      rationalLE (damped m D (x*y)) (add p (fraction one (D*(x*y)))) := by
  intro p
  have e := geometric_mul (m*D) (beta D x) (beta D y) hx hy
  have h := geometric_close (le_trans Common.one_le_two hm) hD (Common.one_le_mul _ _ hx hy)
    (beta_mul_le D x y) (le_trans (add_le_beta_mul D hx hy) (add_le_add_left _ hm))
  exact .andI (rationalLE_congr e.eqSymm (.eqRefl _) h.andE₁)
    (rationalLE_congr (.eqRefl _) (RationalAlgebra.add_congr e.eqSymm (.eqRefl _)) h.andE₂)

theorem damped_block (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (cut : Γ ⊢[PRAAx] le (pw two (m*b)) x) :
    Γ ⊢[PRAAx] rationalLE (damped m D x) (fraction one (pw two b * x)) :=
  geometric_tail (Common.one_le_mul _ _ hm hD) hx
    (le_congr (by ipra_ring) (.eqRefl _) (le_beta D cut))

theorem product_tail (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (cut : Γ ⊢[PRAAx] le (pw two (m*V)) (x*y)) :
    let D := pw two V
    Γ ⊢[PRAAx] rationalLE (multiply (damped m D x) (damped m D y)) (fraction one (D*(x*y))) := by
  intro D
  apply rationalLE_congr (geometric_mul (m*D) (beta D x) (beta D y) hx hy).eqSymm (.eqRefl _)
  exact geometric_tail (Common.one_le_mul _ _ hm (pw_one_le Common.one_le_two V))
    (Common.one_le_mul _ _ hx hy)
    (le_trans (le_congr (by ipra_ring) (.eqRefl _) (le_beta D cut)) (beta_mul_le D x y))

#print axioms damped_bounds
#print axioms product_close
#print axioms damped_block
#print axioms product_tail

end LeanProofs.IPRA.Analysis.BinaryDamping
