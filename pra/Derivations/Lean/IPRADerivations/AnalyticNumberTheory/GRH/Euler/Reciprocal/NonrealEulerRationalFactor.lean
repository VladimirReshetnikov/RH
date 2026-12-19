import IPRADerivations.AnalyticNumberTheory.Zeta.NonrealEulerGaussianDiskFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCenterPayment
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers
import IPRADerivations.Foundations.PowerTactics

/-! The local inequality for the original rational Gaussian product. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRationalFactor

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder
  (mul normSq normSq_one normSq_mul normSq_scale congr_normSq scale oneCode re)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents qmul_represents positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianIntegerFractionPowers (power_represents)
open NonrealEulerGaussianDiskFactor (firstCode secondCode gaussian_disk_factor)
open NonrealEulerCenterPayment (eulerCombination)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real principal factor 1-r, with r=T/(T+V). -/
def principal (T V : PTm n) : PTm n := ofGaussian (scale V oneCode) (T+V)

/-- The complex factor 1-rz, with z represented by a over L. -/
def original (T V L a : PTm n) : PTm n := ofGaussian (firstCode T V L a) ((T+V)*L)

/-- The factor 1-rz² formed from the exact square of the same sample. -/
def square (T V L a : PTm n) : PTm n := ofGaussian (secondCode T V L a) ((T+V)*(L*L))

private theorem power_norm_numeral (z : PTm n) (k : ℕ) :
    Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.power z (num k)) ≐ pw (normSq z) (num k) := by
  induction k with
  | zero =>
    exact ((congr_normSq (ComplexLogarithmRemainder.power_zero z)).eqTrans normSq_one).eqTrans
      (pw_zero _).eqSymm
  | succ k ih =>
    exact (congr_normSq (ComplexLogarithmRemainder.power_succ z (num k))).eqTrans
      ((normSq_mul _ _).eqTrans ((congrMul ih (.eqRefl _)).eqTrans (pw_succ _ _).eqSymm))

private theorem power_add_fixed (D : PTm n) (a b : ℕ) :
    Γ ⊢[PRAAx] pw D (num (a+b)) ≐ pw D (num a)*pw D (num b) :=
  (congrAp2 powF (by
    apply deriveNat
    ipra_simps
    push_cast
    rfl) (.eqRefl D)).eqTrans (pw_add _ _ _)

private theorem principal_power_norm (V : PTm n) :
    Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.power (scale V oneCode) (num 3)) ≐ pw V (num 6) := by
  have norm : Γ ⊢[PRAAx] normSq (scale V oneCode) ≐ pw V two := by
    ipra_rw [normSq_scale V oneCode, normSq_one]
    ipra_pow_eq
  ipra_rw [power_norm_numeral (scale V oneCode) 3, norm]
  ipra_pow_eq

private theorem den_square (D L : PTm n) :
    let Q := pw D (num 3)*(pw (D*L) (num 4)*(D*(L*L)))
    Γ ⊢[PRAAx] Q*Q ≐ pw D (num 16)*pw L (num 12) := by
  ipra_pow_eq

/-- The actual normalized rational product of these three template
factors has norm at most one. -/
theorem rational_factor_bound (T V U W a : PTm n)
    (hD : Γ ⊢[PRAAx] le one (T+V)) (hL : Γ ⊢[PRAAx] le one (U+W))
    (hCoord : Γ ⊢[PRAAx] ZT.eq (re a) (ZT.ofNat U-ZT.ofNat W))
    (hNorm : Γ ⊢[PRAAx] le (normSq a) ((U+W)*(U+W))) :
    Γ ⊢[PRAAx] bounded
      (eulerCombination (principal T V) (original T V (U+W) a) (square T V (U+W) a)) one one := by
  let D := T+V
  let L := U+W
  let x := scale V oneCode
  let y := firstCode T V L a
  let z := secondCode T V L a
  let X := ComplexLogarithmRemainder.power x (num 3)
  let Y := ComplexLogarithmRemainder.power y (num 4)
  let denX := pw D (num 3)
  let denY := pw (D*L) (num 4)
  let denZ := D*(L*L)
  let den := denX*(denY*denZ)
  have hY := positive_product _ _ hD hL
  have hdenX : Γ ⊢[PRAAx] le one denX := pw_one_le hD _
  have hdenY : Γ ⊢[PRAAx] le one denY := pw_one_le hY _
  have hdenZ : Γ ⊢[PRAAx] le one denZ := positive_product _ _ hD (positive_product _ _ hL hL)
  have hYZ := positive_product _ _ hdenY hdenZ
  have hden : Γ ⊢[PRAAx] le one den := positive_product _ _ hdenX hYZ
  have repX := power_represents x D (num 3) hD
  have repY := power_represents y (D*L) (num 4) hY
  have repZ := ofGaussian_represents z denZ hdenZ
  have rep := qmul_represents _ _ X (mul Y z) denX (denY*denZ) hdenX hYZ repX
    (qmul_represents _ _ Y z denY denZ hdenY hdenZ repY repZ)
  have numerator : Γ ⊢[PRAAx] normSq (mul X (mul Y z)) ≐ pw V (num 6)*pw (normSq y) (num 4)*normSq z := by
    have yz : Γ ⊢[PRAAx] normSq (mul Y z) ≐ pw (normSq y) (num 4)*normSq z :=
      (normSq_mul Y z).eqTrans (congrMul (power_norm_numeral y 4) (.eqRefl _))
    exact (normSq_mul X (mul Y z)).eqTrans
      ((congrMul (principal_power_norm V) yz).eqTrans (mul_assoc _ _ _).eqSymm)
  refine bounded_of_cleared _ _ _ _ _ hden (le_refl one) rep ?_
  exact le_congr ((congrMul (one_mul (one : PTm n)) numerator).eqTrans (one_mul _)).eqSymm
    ((congrMul (one_mul (one : PTm n)) (den_square (Γ := Γ) D L)).eqTrans (one_mul _)).eqSymm
    (gaussian_disk_factor T V U W a hCoord hNorm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRationalFactor
