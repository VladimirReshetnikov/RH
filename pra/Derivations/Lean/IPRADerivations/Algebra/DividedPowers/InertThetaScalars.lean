import IPRADerivations.Algebra.DividedPowers.TranslatedInertData
import IPRADerivations.Algebra.DividedPowers.ScalarActionLeading
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScalars
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-! # The scalars of the theta data from its constant

The theta part of the inert criterion has a constant `e` of the theta test, a
scalar `w` with `−e = 2w`, and the coefficient `h` of the quadratic
exponential, a normalized element of the base packet whose image `H` in the
extension satisfies the balance `p·w + α²·H = δ·H`. With `α² = −δ` the
balance reads `p·w = 2δ·H`, so `w` and `H` are determined by `e`:
`w = −e/2` and `H = p·w/(2δ)`.

When `e` is a scalar `e₀·1` these are scalars too, and scalars of the base
packet map to the same scalars of the extension. `theta_scalar_balance`
proves the three conditions `norm`, `he` and `balance` of the criterion for
`w = (−e₀/2)·1` and `h = (p·w/(2δ))·1`, from inverses of `2` and `δ` modulo
the precision; `inert_theta_scalars` takes the inverses computed by
`primePowerInverse` at an odd prime with `x² + δ` rootless. What remains of
the theta data is then the table `P` with `P(0) = 1`, the term `t` and the
test itself with the constant `e₀·1`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_mul' rem_add_congr rem_mul_congr)
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Scalars with equal remainders modulo the modulus scale alike. -/
theorem scale_of_rem (q F a b V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] coeffScale q F a V ≐ coeffScale q F b V :=
  (scale_rem q F a V hq).eqTrans ((scale_scalar_congr q F V h).eqTrans (scale_rem q F b V hq).eqSymm)

variable [MonicCoefficients] [CoordinateCoefficients]

/-- For a scalar constant `e₀·1`: the scalar `w = (−e₀/2)·1` and the coefficient
`h = (p·w/(2δ))·1` satisfy the normalization, `−e = 2w` and the balance. -/
theorem theta_scalar_balance (φ : PTm 2) (q p D R S J r s x α δ e₀ i2 iδ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom φ q D R S q J r s x)
    (hα : Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (inv2 : Γ ⊢[PRAAx] rem (two * i2) q ≐ one) (invδ : Γ ⊢[PRAAx] rem (δ * iδ) q ≐ one) :
    let w₀ := pred q * (i2 * e₀)
    let T := p * (i2 * w₀)
    let H := inst2 φ (coeffScalar q D R S (iδ * T)) x
    Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
      coeffScale q J (pred q) (coeffScalar q J r s e₀) ≐ coeffScale q J two (coeffScalar q J r s w₀) ⋏
      coeffAdd q J (coeffScale q J p (coeffScalar q J r s w₀))
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H := by
  intro w₀ T H
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have hM := Common.pos_of_one_le pos
  let U := coeffUnit q J r s
  have one_rem : Γ ⊢[PRAAx] rem one q ≐ one := (Division.div_mod_of_lt hM hq).andE₂
  have i2' : Γ ⊢[PRAAx] rem (two * i2) q ≐ rem one q := inv2.eqTrans one_rem.eqSymm
  have iδ' : Γ ⊢[PRAAx] rem (δ * iδ) q ≐ rem one q := invδ.eqTrans one_rem.eqSymm
  have eH : Γ ⊢[PRAAx] H ≐ coeffScalar q J r s (iδ * T) :=
    map_scalar_value φ q D R S q J r s x (iδ * T) pos pos hom
  have n1 : Γ ⊢[PRAAx] coeffScale q J one H ≐ H :=
    (scalar_right_congr q J one eH).eqTrans ((coeff_scale_one_scale q J (iδ * T) U pos).eqTrans eH.eqSymm)
  -- `−e = 2w`
  have ce : Γ ⊢[PRAAx] rem (pred q * e₀) q ≐ rem (two * w₀) q :=
    (congrAp2 remF (one_mul (pred q * e₀)).eqSymm (.eqRefl q)).eqTrans
      ((rem_mul_congr hM i2' (.eqRefl (rem (pred q * e₀) q))).eqSymm.eqTrans
        (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (two * i2) * (pred q * e₀) ≐ two * (pred q * (i2 * e₀)))
          (.eqRefl q)))
  have he : Γ ⊢[PRAAx] coeffScale q J (pred q) (coeffScalar q J r s e₀) ≐
      coeffScale q J two (coeffScalar q J r s w₀) :=
    (Coefficients.scale_mul q J (pred q) e₀ U pos).eqTrans
      ((scale_of_rem q J _ _ U pos ce).eqTrans (Coefficients.scale_mul q J two w₀ U pos).eqSymm)
  -- the balance
  have red : Γ ⊢[PRAAx] coeffScale q J one α ≐ α :=
    (monic_unit_action q J r s α hq hJ hr).eqSymm.eqTrans hα
  have a2 : Γ ⊢[PRAAx] coeffPower q J r s α two ≐ coeffScalar q J r s (pred q * δ) :=
    (coeff_power_two_eq_mul q J r s α hq hJ hr red).eqTrans
      (sqα.eqTrans (Coefficients.scale_mul q J (pred q) δ U pos))
  have t2 : Γ ⊢[PRAAx] coeffMul q J r s (coeffPower q J r s α two) H ≐
      coeffScalar q J r s ((pred q * δ) * (iδ * T)) :=
    (mul_pair_congr q J r s a2 eH).eqTrans (coeff_scalar_mul q J r s _ _ hq hJ hr)
  have t1 : Γ ⊢[PRAAx] coeffScale q J p (coeffScalar q J r s w₀) ≐ coeffScale q J (p * w₀) U :=
    Coefficients.scale_mul q J p w₀ U pos
  have lhs : Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p (coeffScalar q J r s w₀))
      (coeffMul q J r s (coeffPower q J r s α two) H) ≐
      coeffScale q J (p * w₀ + (pred q * δ) * (iδ * T)) U :=
    (sum_congr q J t1 t2).eqTrans (Coefficients.scalar_add_vec q J _ _ U pos).eqSymm
  have rhs : Γ ⊢[PRAAx] coeffScale q J δ H ≐ coeffScale q J (δ * (iδ * T)) U :=
    (scalar_right_congr q J δ eH).eqTrans (Coefficients.scale_mul q J δ (iδ * T) U pos)
  have c1 : Γ ⊢[PRAAx] rem (δ * (iδ * T)) q ≐ rem T q :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] δ * (iδ * T) ≐ (δ * iδ) * T) (.eqRefl q)).eqTrans
      ((rem_mul_congr hM iδ' (.eqRefl (rem T q))).eqTrans (congrAp2 remF (one_mul T) (.eqRefl q)))
  have c2 : Γ ⊢[PRAAx] rem (p * w₀) q ≐ rem (two * T) q :=
    (congrAp2 remF (one_mul (p * w₀)).eqSymm (.eqRefl q)).eqTrans
      ((rem_mul_congr hM i2' (.eqRefl (rem (p * w₀) q))).eqSymm.eqTrans
        (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (two * i2) * (p * w₀) ≐ two * (p * (i2 * w₀)))
          (.eqRefl q)))
  have c3 : Γ ⊢[PRAAx] rem ((pred q * δ) * (iδ * T)) q ≐ rem (pred q * T) q :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (pred q * δ) * (iδ * T) ≐ pred q * (δ * (iδ * T)))
      (.eqRefl q)).eqTrans (rem_mul_congr hM (.eqRefl (rem (pred q) q)) c1)
  have e4 : Γ ⊢[PRAAx] two * T + pred q * T ≐ T + q * T :=
    (by ipra_ring : Γ ⊢[PRAAx] two * T + pred q * T ≐ T + succ (pred q) * T).eqTrans
      (congrAdd (.eqRefl T) (congrMul hM.eqSymm (.eqRefl T)))
  have c4 : Γ ⊢[PRAAx] rem (two * T + pred q * T) q ≐ rem T q :=
    (congrAp2 remF e4 (.eqRefl q)).eqTrans (rem_add_mul' hM)
  have cb : Γ ⊢[PRAAx] rem (p * w₀ + (pred q * δ) * (iδ * T)) q ≐ rem (δ * (iδ * T)) q :=
    (rem_add_congr hM c2 c3).eqTrans (c4.eqTrans c1.eqSymm)
  exact .andI n1 (.andI he (lhs.eqTrans ((scale_of_rem q J _ _ U pos cb).eqTrans rhs.eqSymm)))

/-- The same at an odd prime with `x² + δ` rootless, with the computed inverses. -/
theorem inert_theta_scalars (φ : PTm 2) (p k D R S J r s x α δ e₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ)) :
    let q := pw p k
    let i2 := primePowerInverse p k two
    let iδ := primePowerInverse p k δ
    let w₀ := pred q * (i2 * e₀)
    let T := p * (i2 * w₀)
    let H := inst2 φ (coeffScalar q D R S (iδ * T)) x
    Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
      coeffScale q J (pred q) (coeffScalar q J r s e₀) ≐ coeffScale q J two (coeffScalar q J r s w₀) ⋏
      coeffAdd q J (coeffScale q J p (coeffScalar q J r s w₀))
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H := by
  intro q i2 iδ w₀ T H
  have h2 := hp.andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  exact theta_scalar_balance φ q p D R S J r s x α δ e₀ i2 iδ hq hJ hr hom hα sqα
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] two * primePowerInverse p k two ≐
        primePowerInverse p k two * two) (.eqRefl _)).eqTrans
      (prime_power_inverse p k two hp hk (two_nonzero_of_odd p h2 odd)))
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] δ * primePowerInverse p k δ ≐
        primePowerInverse p k δ * δ) (.eqRefl _)).eqTrans
      (prime_power_inverse p k δ hp hk (noRoot_not_dvd (le_trans Common.one_le_two h2) miss)))

#print axioms scale_of_rem
#print axioms theta_scalar_balance
#print axioms inert_theta_scalars

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
