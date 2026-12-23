import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLiftProduct
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicNormalization
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalOrderMultipliers
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalRestoredValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDyadicFees

/-! # A rational product for the two determinant multipliers

The factors can be computed independently. If they are field norms,
raise each to the common degree divided by its own degree before
applying the criterion. Use the normalized product for the global
height, and the original product at the finite places. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDyadicRounding (normalized_bound normalized_recover ratio_liveness)
open RationalGaussianEmbedding (embed)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (log_of_power_cap)
open RationalPrimeValuation (nonzero nonzero_congr value restored_nonzero restored_lower)
open RationalProductBounds (nonzero_product)
open RationalProductNormalization (positiveRatios)
open RationalProductValues (orderPower order_power_nonneg order_power_nonzero)
open RationalScalarPowerGaussianEmbedding (powerF)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open TerminalRateAccount (initial rates)
open TerminalRateBudget (at_columns)
open TerminalRateExactFees (Arch)

variable {Γ : List (Fm PTm 1)} (F : DyadicLift) (R : PTm 1) (f : PTm 2) (e m : PTm 1)
  {D p q₁ q₂ : PTm 1}

/-- R is the contribution of the selected columns. The remaining entries
are the contributions of the individual lifts. -/
def raw := multiply R (RationalFiniteProduct.product f m F.u)

def scaled := RationalDyadicRounding.normalized R f F.top F.bottom e m F.u

def scales := RationalFiniteProduct.product (Lift.scalar (RationalDyadicRounding.scalar F.top F.bottom)).factor m F.u

theorem ratios_positive (h : Γ ⊢[PRAAx] F.prices m D) :
    Γ ⊢[PRAAx] positiveRatios F.top F.bottom m F.u := by
  unfold positiveRatios
  ipra_enter [hi]
  exact (h.allOpen.wk.impE hi).andE₁

theorem recover (h : Γ ⊢[PRAAx] F.prices m D) :
    Γ ⊢[PRAAx] multiply (F.scaled R f e m) (scalarPower (F.scales m) e) ≐ F.raw R f m := by
  have eq := Lift.scalar_product (Γ := Γ) (RationalDyadicRounding.scalar F.top F.bottom) m F.u
  exact (multiply_congr (.eqRefl (F.scaled R f e m)) (congrAp2 powerF (.eqRefl e) eq)).eqTrans
    (normalized_recover R f e (F.ratios_positive m h))

theorem scaled_nonzero (h : Γ ⊢[PRAAx] F.prices m D)
    (live : Γ ⊢[PRAAx] nonzero (F.raw R f m)) :
    Γ ⊢[PRAAx] nonzero (F.scaled R f e m) :=
  restored_nonzero (F.recover R f e m h) live

theorem scaled_lower (P u v j : PTm 1) (t : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p) (h₁ : Γ ⊢[PRAAx] le two q₁) (h₂ : Γ ⊢[PRAAx] le two q₂)
    (h : Γ ⊢[PRAAx] F.prices m D) (live : Γ ⊢[PRAAx] nonzero (F.raw R f m))
    (low : Γ ⊢[PRAAx] zle t (value p (scalarPower (F.raw R f m) P))) :
    let W := F.comparison.withOrders q₁ q₂
    let g := (W.ratios.auxiliary j).multiplier j
    let z := (W.correction j).q v m
    Γ ⊢[PRAAx] zle t (value p (scalarPower (F.scaled R f e m) P) +
      ZT.ofNat (e*P)*(ZT.ofNat u*value p g + value p z)) := by
  intro W g z
  have hc : Γ ⊢[PRAAx] nonzero (F.scales m) :=
    nonzero_congr (Lift.scalar_product (RationalDyadicRounding.scalar F.top F.bottom) m F.u).eqSymm
      (nonzero_product _ _ _ (ratio_liveness (F.ratios_positive m h)))
  have bound := restored_lower (K := orderPower q₁ q₂ j v) (g := orderPower q₁ q₂ j two)
    P u t hp (F.recover R f e m h) live hc
    (order_power_nonzero j v h₁ h₂) (order_power_nonneg q₁ q₂ j two hp)
    (order_power_nonneg q₁ q₂ j v hp) low
  exact bound

theorem scaled_log (P k r : PTm 1) (b : Arch)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] F.prices m D)
    (live : Γ ⊢[PRAAx] nonzero (F.raw R f m))
    (caps : Γ ⊢[PRAAx] RationalProductNormalization.factorCaps f F.top F.bottom e m F.u) :
    let z := rates b D k
    (Γ ⊢[PRAAx] bounded (embed R) (pw (z.numerator k r) e) (pw (z.denominator k r) e)) →
    (Γ ⊢[PRAAx] chartLogBound (F.scaled R f e m) P e (monus k r) D b) := by
  intro z gram
  have price := at_columns (initial b) D k r hd
  have cap := normalized_bound (R := R) (U := pw (z.numerator k r) e)
    (V := pw (z.denominator k r) e) (pw_one_le price.andE₁.andE₂ e) gram
    (F.ratios_positive m h) caps
  exact log_of_power_cap e P hd (F.scaled_nonzero R f e m h live) cap price

#print axioms ratios_positive
#print axioms recover
#print axioms scaled_nonzero
#print axioms scaled_lower
#print axioms scaled_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
