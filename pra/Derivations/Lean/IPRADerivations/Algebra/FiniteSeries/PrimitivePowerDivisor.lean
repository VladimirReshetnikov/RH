import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FirstDivisiblePower
import IPRADerivations.Algebra.FiniteSeries.PrimitiveProduct

/-! # Detecting primitivity with one power

If b divides a power of a, primitivity of Z^b at period a implies
primitivity of Z at period ab. This also works in rings with zero
divisors because each separation comes with an inverse witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (firstDivisiblePower first_divisible_quotient)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem primitive_residue_power_divisor (p k F R S Z a b t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (cover : Γ ⊢[PRAAx] dvd b (pw a t))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (a*b) ≐ coeffUnit (pw p k) F R S)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z b) a) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (a*b) := by
  have hq := le_trans hp (le_base_pw hk)
  have cycle := coeff_power_factor_period _ _ _ _ _ _ _ hq hF hR period
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hp,hk,hF,hR,ha,hb,cover,cycle,gen]
    using [pw,dvd,rem,subst_primitiveResidue,subst_coeffPower,subst_coeffUnit]
  ipra_scope i sh Δ shifting [p,k,F,R,S,Z,a,b,t]
  let e := firstDivisiblePower a' b' i t'
  have hit := first_divisible_quotient a' b' i t' ha hb hi ne cover
  have hq := le_trans hp (le_base_pw hk)
  refine separation_error_of_power _ _ _ _ _ _ (pw a' e) hp hk hF hR ?_
  have eq := (coeff_power_mul _ _ _ S' Z' i (pw a' e) hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) hit.andE₁).eqTrans
      (coeff_power_mul _ _ _ _ _ _ _ hq hF hR))
  ipra_rw [eq] using [subst_separationError]
  exact primitive_residue_off_period _ _ _ _ _ _ _ _ ha cycle gen hit.andE₂

/-- Remove the part b of a second factor b*u covered by a power of a.
Only the order-u test remains in addition to the order-a test. -/
theorem primitive_residue_factored (p k F R S Z a b u t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (cover : Γ ⊢[PRAAx] dvd b (pw a t))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (a*b*u) ≐ coeffUnit (pw p k) F R S)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z (b*u)) a)
    (rest : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z (a*b)) u) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (a*b*u) := by
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul ha hb)
  refine primitive_residue_product _ _ _ _ _ _ _ _ hp hk hF hR pos period ?_ rest
  refine primitive_residue_power_divisor _ _ _ _ _ _ _ _ _ hp hk hF hR ha hb cover
    (coeff_power_factor_period _ _ _ _ _ _ _ hq hF hR period) ?_
  ipra_rw [(coeff_power_mul _ _ _ _ Z u b hq hF hR).eqSymm,mul_comm u b]
    using [subst_primitiveResidue,subst_coeffPower]
  exact gen

/-- If b divides a power of two, a root of period 2b needs just
one separation test, at the halfway exponent b. -/
theorem primitive_residue_half (p k F R S Z b t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] le one b) (cover : Γ ⊢[PRAAx] dvd b (pw two t))
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (two*b) ≐ coeffUnit (pw p k) F R S)
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z b)) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (two*b) := by
  refine primitive_residue_power_divisor _ _ _ _ _ _ _ _ t hp hk hF hR Common.one_le_two hb
    cover period ?_
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hp,hk,hF,hR,sep] using
    [pw,subst_separationError,subst_coeffPower,two,one]
  ipra_scope i sh Δ shifting [Z,b]
  have hq := le_trans hp (le_base_pw hk)
  have idx := le_antisymm (Common.le_of_lt_succ hi) (OrderTactics.one_le_of_ne_zero ne)
  have eq := (coeff_power_mul _ _ _ (sh S) Z' b' i hq hF hR).eqSymm.eqTrans
    (coeff_power_congr _ _ _ _ (.eqRefl _)
      ((congrMul (.eqRefl b') idx).eqTrans (Common.mul_one_right _)))
  ipra_rw [eq] using [subst_separationError]
  exact sep

#print axioms primitive_residue_half
#print axioms primitive_residue_factored
#print axioms primitive_residue_power_divisor

end LeanProofs.IPRA.Algebra.FiniteSeries
