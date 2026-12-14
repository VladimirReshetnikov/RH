import IPRADerivations.Algebra.FiniteSeries.QuadraticWeightProduct
import IPRADerivations.Algebra.FiniteSeries.QuadraticWeightShift
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows

/-! # Two cleared integrations with a quadratic root

Keep the inner denominator k independent of the second index.
The coefficient choices use the inverses of the prime-to-p parts
of k and j and the remaining powers of ρ. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open LogWeight

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticInner (p h F R S ρ U V a k χ : PTm n) :=
  let q := pw p h
  let mul := coeffMul q F R S
  let w := quadraticWeight q F R S ρ U a (val p k)
  coeffScale q F (cofactorInverse p h k) (mul w (mul V χ))
omit [Coefficients] in
ipra_subst quadraticInner [pw,subst_cofactorInverse,subst_quadraticWeight,val]

def quadraticOuter (p h F R S ρ U V a b k j χ ω : PTm n) :=
  let q := pw p h
  let mul := coeffMul q F R S
  let w := quadraticWeight q F R S ρ U (a+b) (val p k + val p j)
  coeffScale q F (cofactorInverse p h j * cofactorInverse p h k) (mul w (mul (mul V χ) ω))
omit [Coefficients] in
ipra_subst quadraticOuter [pw,subst_cofactorInverse,subst_quadraticWeight,val]

variable [ModularCoefficients]

theorem coeff_cofactor_scale (p h F k A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k) :
    let q := pw p h
    Γ ⊢[PRAAx] coeffScale q F k (coeffScale q F (cofactorInverse p h k) A) ≐
      coeffScale q F (pw p (val p k)) A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  have e := cofactor_inverse_mul p h k one hp hh hk
  ipra_rw [Common.mul_one_right,Common.mul_one_right] at e using [rem]
  exact (scale_mul _ _ _ _ _ pos).eqTrans (coeff_scale_residue _ _ _ _ _ pos e)

theorem quadratic_inner_row (p h F R S ρ U V r k χ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] le (two * val p k) (succ r)) :
    let q := pw p h
    let mul := coeffMul q F R S
    let A := quadraticInner p h F R S ρ U V (succ r) k χ
    Γ ⊢[PRAAx] mul ρ (coeffScale q F k A) ≐ coeffScale q F p (mul (coeffPower q F R S ρ r) χ) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_cofactor_scale _ _ _ _ _ hp hh hk)).eqTrans ?_
  exact quadratic_weight_product _ _ _ _ _ _ _ _ _ _ _ hq hF hR root inv hi

theorem quadratic_outer_row (p h F R S ρ U V a b k j χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (hj : Γ ⊢[PRAAx] le one j)
    (hi : Γ ⊢[PRAAx] le (two * val p k) a)
    (ho : Γ ⊢[PRAAx] le (two * (val p k + val p j)) (a+b)) :
    let q := pw p h
    let mul := coeffMul q F R S
    let A := quadraticInner p h F R S ρ U V a k χ
    let H := quadraticOuter p h F R S ρ U V a b k j χ ω
    Γ ⊢[PRAAx] coeffScale q F j H ≐ mul A (mul (coeffPower q F R S ρ b) ω) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := le_trans Common.one_le_two hq
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  refine (coeff_scale_residue _ _ _ _ _ pos (cofactor_inverse_mul p h j _ hp hh hj)).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _
    (quadratic_weight_shift_product _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR root hi ho))
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm
  ipra_rw [mul_comm (pw p (val p j))] using [subst_coeffScale]

#print axioms coeff_cofactor_scale
#print axioms quadratic_inner_row
#print axioms quadratic_outer_row

end LeanProofs.IPRA.Algebra.FiniteSeries
