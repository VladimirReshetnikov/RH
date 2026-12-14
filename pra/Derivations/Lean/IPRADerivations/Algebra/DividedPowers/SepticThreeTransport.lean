import IPRADerivations.Algebra.DividedPowers.InitialMap
import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.DividedPowers.SepticScalars
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # The inert quadratic coefficient and its image at three

Choose h = −3K/7 in the source algebra. The exponent-one power
normalizes the input before the three scalar multiplications.
The identities for h, K and a then pass to the target under a
coefficient homomorphism by evaluating the first row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse subst_primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num subst_num)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def septicThreeWeight (q F R S K k : PTm n) :=
  let j := primePowerInverse (num 3) k (num 7)
  coeffScale q F (pred q) (coeffScale q F j (coeffScale q F (num 3) (coeffPower q F R S K one)))
omit [Coefficients] in
ipra_subst septicThreeWeight [subst_coeffScale,subst_coeffPower,subst_primePowerInverse,subst_num]

variable [ModularCoefficients] (c : TableContext Γ)

theorem septic_three_weight (K k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let h := septicThreeWeight c.q c.F c.R c.S K k
    FixedCoefficient c h ∧ 7 * constantTable c h = -(3 * constantTable c K) := by
  intro h
  let j := primePowerInverse (num 3) k (num 7)
  have inv : Γ ⊢[PRAAx] rem (j * num 7) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse (num 3) k (num 7)
      (prime_num 3 1 (by decide) (by decide) (by decide)) hk
      (.impI (not_dvd_num 7 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have unit := table_scalar_inverse c (num 7) j inv
  rw [table_scalar_num] at unit
  norm_num at unit
  refine ⟨(((FixedCoefficient.power c K one).scale (num 3)).scale j).scale (pred c.q),?_⟩
  have shift : constantTable c h =
      -(tableScalar c j * (3 * constantTable c K)) := by
    let t := coeffScale c.q c.F (num 3) (coeffPower c.q c.F c.R c.S K one)
    have neg : constantTable c h = -constantTable c (coeffScale c.q c.F j t) :=
      of_table_const_neg c _
    unfold t at neg
    rw [neg,constant_table_scale,constant_table_scale_num,constant_power_one]
    norm_num
  rw [shift]
  linear_combination -3 * constantTable c K * unit

variable (b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (hn : Γ ⊢[PRAAx] le one c.N)

include hom hn in
theorem septic_three_transport (k a K : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k)
    (ha : constantTable c a ^ 2 = 3 * constantTable c K)
    (hs : constantTable c K ^ 2 = 7) :
    let H := inst2 f (septicThreeWeight c.q c.F c.R c.S K k) x
    let L := constantTable b (inst2 f K x)
    constantTable b (inst2 f a x) ^ 2 = 3 * L ∧ L ^ 2 = 7 ∧
    (Γ ⊢[PRAAx] coeffMul b.q b.F b.R b.S (coeffUnit b.q b.F b.R b.S) H ≐ H) ∧
    7 * constantTable b H = -(3 * L) := by
  obtain ⟨fixed,weight⟩ := septic_three_weight c K k hq hk
  let F := initialMap c b f x hom hn
  have curve := congrArg F ha
  have square := congrArg F hs
  have balance := congrArg F weight
  simp only [F,map_mul,map_pow,map_ofNat,map_neg,initialMap_constant] at curve square balance
  exact ⟨curve,square,FixedCoefficient.map c b f x hom fixed,balance⟩

#print axioms subst_septicThreeWeight
#print axioms septic_three_weight
#print axioms septic_three_transport

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
