import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerGaussianDiskFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCenterPayment
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers

/-! The local inequality for the original rational Gaussian product. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRationalFactor

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder
  (mul normSq normSq_one normSq_mul normSq_scale congr_normSq scale oneCode re)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents qmul qmul_represents positive_product represents)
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
    change Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.power z zero) ≐ pw (normSq z) zero
    exact ((congr_normSq (ComplexLogarithmRemainder.power_zero z)).eqTrans normSq_one).eqTrans
      (pw_zero _).eqSymm
  | succ k ih =>
    change Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.power z (succ (num k))) ≐
      pw (normSq z) (succ (num k))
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
  have norm : Γ ⊢[PRAAx] normSq (scale V oneCode) ≐ pw V two :=
    (normSq_scale V oneCode).eqTrans ((congrMul (.eqRefl _) normSq_one).eqTrans
      (((pw_succ V one).eqTrans (congrMul (pw_one V) (.eqRefl V))).eqTrans (by ipra_ring)).eqSymm)
  exact (power_norm_numeral (scale V oneCode) 3).eqTrans
    ((congrAp2 powF (.eqRefl _) norm).eqTrans
      ((pw_pow V two (num 3)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl V))))

private theorem den_square (D L : PTm n) :
    let Q := pw D (num 3)*(pw (D*L) (num 4)*(D*(L*L)))
    Γ ⊢[PRAAx] Q*Q ≐ pw D (num 16)*pw L (num 12) := by
  have mid := natEq (pw_mul_bases (Γ := Γ) D L (num 4))
  have dx : Γ ⊢[PRAAx] pw D (num 8) ≐ (pw D (num 3)*pw D (num 4))*D :=
    (pw_succ D (num 7)).eqTrans (congrMul (power_add_fixed D 3 4) (.eqRefl D))
  have lx : Γ ⊢[PRAAx] pw L (num 6) ≐ (pw L (num 4)*L)*L :=
    (pw_succ L (num 5)).eqTrans (congrMul (pw_succ L (num 4)) (.eqRefl L))
  have d2 := natEq (power_add_fixed (Γ := Γ) D 8 8)
  have l2 := natEq (power_add_fixed (Γ := Γ) L 6 6)
  apply deriveNat
  ipra_simps
  rw [mid,d2,l2,natEq dx,natEq lx]
  ipra_simps
  ring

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
  have repYZ := qmul_represents _ _ Y z denY denZ hdenY hdenZ repY repZ
  have rep : Γ ⊢[PRAAx] represents
      (eulerCombination (principal T V) (original T V L a) (square T V L a))
      (mul X (mul Y z)) den :=
    qmul_represents _ _ X (mul Y z) denX (denY*denZ) hdenX hYZ repX repYZ
  have clear := gaussian_disk_factor T V U W a hCoord hNorm
  have numerator : Γ ⊢[PRAAx] normSq (mul X (mul Y z)) ≐ pw V (num 6)*pw (normSq y) (num 4)*normSq z := by
    refine (normSq_mul X (mul Y z)).eqTrans ((congrMul (principal_power_norm V)
      ((normSq_mul Y z).eqTrans (congrMul (power_norm_numeral y 4) (.eqRefl _)))).eqTrans ?_)
    ipra_ring
  have denominator : Γ ⊢[PRAAx] den*den ≐ pw D (num 16)*pw L (num 12) := den_square D L
  have numeratorCleared : Γ ⊢[PRAAx] (one*one)*normSq (mul X (mul Y z)) ≐
      pw V (num 6)*pw (normSq y) (num 4)*normSq z :=
    (congrMul (one_mul one) (.eqRefl _)).eqTrans ((one_mul _).eqTrans numerator)
  have denominatorCleared : Γ ⊢[PRAAx] (one*one)*(den*den) ≐ pw D (num 16)*pw L (num 12) :=
    (congrMul (one_mul one) (.eqRefl _)).eqTrans ((one_mul _).eqTrans denominator)
  exact bounded_of_cleared _ _ _ _ _ hden (le_refl one) rep
    (le_congr numeratorCleared.eqSymm denominatorCleared.eqSymm clear)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRationalFactor
