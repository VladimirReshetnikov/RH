import IPRADerivations.Algebra.DividedPowers.FixedCoefficient
import IPRADerivations.Algebra.DividedPowers.NumeralNorm
import IPRADerivations.Foundations.NumeralPrimes

/-! # Scalar identities for the original degree-seven map

For K² = 7 and i² = −1 the speed α = iK has norm seven. The
theta shift e = 4K gives the correction w = −2K. With 7H = −3K
this yields 3w + α²H = 7H. Powers of exponent one choose fixed
representatives without requiring i or K to be normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def septicAlpha (q F R S i K : PTm n) :=
  coeffPower q F R S (coeffMul q F R S i K) one
omit [Coefficients] in
ipra_subst septicAlpha [subst_coeffPower,subst_coeffMul]

def septicShift (q F R S K : PTm n) :=
  coeffScale q F (num 4) (coeffPower q F R S K one)
omit [Coefficients] in
ipra_subst septicShift [subst_coeffScale,subst_coeffPower,subst_num]

def septicCorrection (q F R S K : PTm n) :=
  coeffScale q F (pred q) (coeffScale q F two (coeffPower q F R S K one))
omit [Coefficients] in
ipra_subst septicCorrection [subst_coeffScale,subst_coeffPower]

variable [ModularCoefficients] (c : TableContext Γ)

theorem constant_power_one (K : PTm n) :
    constantTable c (coeffPower c.q c.F c.R c.S K one) = constantTable c K :=
  (constant_table_power_num c K 1).trans (_root_.pow_one _)

theorem septic_scalars (i K H : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (hi : constantTable c i ^ 2 = -1) (hk : constantTable c K ^ 2 = 7)
    (fixed : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) H ≐ H)
    (balance : 7 * constantTable c H = -(3 * constantTable c K)) :
    let M := coeffMul c.q c.F c.R c.S
    let L := coeffScale c.q c.F
    let α := septicAlpha c.q c.F c.R c.S i K
    let e := septicShift c.q c.F c.R c.S K
    let w := septicCorrection c.q c.F c.R c.S K
    (Γ ⊢[PRAAx] M (coeffUnit c.q c.F c.R c.S) α ≐ α) ∧
    (Γ ⊢[PRAAx] M α α ≐ L (pred c.q) (coeffScalar c.q c.F c.R c.S (num 7))) ∧
    (Γ ⊢[PRAAx] L one H ≐ H) ∧
    (Γ ⊢[PRAAx] L (pred c.q) e ≐ L two w) ∧
    (Γ ⊢[PRAAx] coeffAdd c.q c.F (L (num 3) w)
      (M (coeffPower c.q c.F c.R c.S α two) H) ≐ L (num 7) H) ∧
    constantTable c α = constantTable c i * constantTable c K ∧
    14 * constantTable c (coeffZero c.q c.F) + constantTable c e = 4 * constantTable c K := by
  intro M L α e w
  have fu := FixedCoefficient.unit c
  have fh : FixedCoefficient c H := fixed
  have fα : FixedCoefficient c α := FixedCoefficient.power c _ one
  have fk := FixedCoefficient.power c K one
  have fe : FixedCoefficient c e := fk.scale _
  have fw : FixedCoefficient c w := (fk.scale _).scale _
  have speed : constantTable c α = constantTable c i * constantTable c K :=
    (constant_power_one c _).trans (constant_table_mul c _ _)
  have sq : constantTable c α ^ 2 = -7 := by
    rw [speed,mul_pow,hi,hk]
    ring
  have shift : constantTable c e = 4 * constantTable c K := by
    unfold e septicShift
    rw [constant_table_scale_num,constant_power_one]
    norm_num
  have neg (x : PTm n) : constantTable c (L (pred c.q) x) = -constantTable c x :=
    of_table_const_neg c _
  have corr : constantTable c w = -(2 * constantTable c K) := by
    refine (neg _).trans ?_
    rw [constant_table_two,constant_power_one]
  refine ⟨fα,?_,fh.normalized,?_,?_,speed,?_⟩
  · refine (fα.mul α).eq_of_constant ((fu.scale (num 7)).scale (pred c.q)) hn ?_
    refine (constant_table_mul c α α).trans ?_
    refine Eq.trans ?_ (neg _).symm
    unfold coeffScalar
    rw [← _root_.pow_two,sq,constant_table_scale_num,constant_table_one]
    norm_num
  · refine (fe.scale (pred c.q)).eq_of_constant (fw.scale two) hn ?_
    refine (neg e).trans ?_
    rw [shift,constant_table_two,corr]
    ring
  · have product := (FixedCoefficient.power c α two).mul H
    refine ((fw.scale (num 3)).add product).eq_of_constant (fh.scale (num 7)) hn ?_
    have square : constantTable c (coeffPower c.q c.F c.R c.S α two) = constantTable c α ^ 2 :=
      of_table_const_square c α
    rw [constant_table_add,constant_table_scale_num,constant_table_mul,square,sq,corr,
      constant_table_scale_num]
    norm_num
    linear_combination -2 * balance
  · rw [constant_table_zero,shift]
    ring

#print axioms subst_septicAlpha
#print axioms subst_septicShift
#print axioms subst_septicCorrection
#print axioms constant_power_one
#print axioms septic_scalars

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
