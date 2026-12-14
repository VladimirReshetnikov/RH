import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot
import IPRADerivations.Algebra.DividedPowers.SepticThreeCurve
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # The inert curve at three in the signed packet

Choose b = 2. The degree is eight, and 2 X⁸ = −3 in the
coefficient ring. The two nilpotent lifts now give a⁴ = 63
without any root or curve assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree inert_square)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_three_degree :
    Γ ⊢[PRAAx] inertDegree (num 3 : PTm n) ≐ num 8 := by
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  exact succ_inj ((inert_square _ hp).eqTrans
    (Foundations.NumeralPrimes.num_mul 3 3))

theorem inert_three_width :
    Γ ⊢[PRAAx] le two (inertDegree (num 3 : PTm n)) :=
  le_congr (.eqRefl _) inert_three_degree.eqSymm (num_le (a := 2) (b := 8) (by decide))

theorem inert_three_curve (k S N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let j := primePowerInverse p k two
    let D := inertDegree p
    let R := weightedRoot q p (pred q * j)
    let X := MonicBasis.basis q D one
    let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
    let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
    let hR := weighted_root_lt q p D (pred q * j) (le_trans Common.one_le_two hq) hD
    let c : TableContext Γ := ⟨q,D,R,S,N,hq,hD,hR⟩
    let a := constantTable c (septicThreeCoefficient q D R S X (primePowerInverse p k (num 32)) k)
    let K := constantTable c (septicThreeRadical q D R S (primePowerInverse p k (num 32)) k)
    K ^ 2 = 7 ∧ a ^ 2 = 3 * K ∧ a ^ 4 = 63 := by
  intro p q j D R X hq hD hR c a K
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have odd : Γ ⊢[PRAAx] rem p two ≐ one :=
    (div_mod_unique (z := succ two) (q := one) (r := one) (K' := one)
      (by ipra_ring) (le_refl two)).andE₂
  have inv := prime_power_inverse p k (num 32) hp hk
    (.impI (not_dvd_num 32 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have inv2 := prime_power_inverse p k two hp hk
    (.impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  refine septic_three_curve c X _ k (odd_power p k odd) inv
    (coeff_multiple_nilpotent p k D R S _ k hp.andE₁ hk hD hR (le_refl _)) ?_
  let U := coeffUnit q D R S
  have root : Γ ⊢[PRAAx] coeffPower q D R S X (num 8) ≐
      coeffScale q D (num 3) (coeffScale q D (pred q * j) U) :=
    (coeff_power_congr _ _ _ _ (.eqRefl X) inert_three_degree.eqSymm).eqTrans
      (weighted_root_power q p D S _ hq inert_three_width)
  have hj : 2 * tableScalar c j = 1 := by
    have h := table_scalar_inverse c (num 2) j inv2
    rw [table_scalar_num] at h
    simpa using h
  have hu : constantTable c (coeffScale q D (pred q * j) U) = -tableScalar c j := by
    refine (constant_table_congr c (scale_mul q D (pred q) j U (table_modulus_pos c)).eqSymm).trans ?_
    exact of_table_const_neg c _
  rw [← constant_table_power_num,constant_table_congr c root]
  change 2 * constantTable c (coeffScale c.q c.F (num 3) (coeffScale q D (pred q * j) U)) = _
  rw [constant_table_scale,table_scalar_num,hu]
  norm_num
  linear_combination 3 * hj

#print axioms inert_three_degree
#print axioms inert_three_width
#print axioms inert_three_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
