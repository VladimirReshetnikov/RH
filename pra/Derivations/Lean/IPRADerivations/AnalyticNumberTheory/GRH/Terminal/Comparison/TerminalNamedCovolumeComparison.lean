import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedComparison
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedExponentialRationalReflection
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # The terminal comparison on one named covolume

The original lower and upper exponential bounds concern the same
squared covolume. After reflecting their order through the signed
exponential, use the cleared short-form upper exponent as the common
signed volume bound. This gives the arithmetic terminal rows without
computing a logarithm of the determinant.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNamedCovolumeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianSignedExponentialRationalReflection (signed_exponential_reflects_rational_order)
open GaussianSignedRealExponentialOrder (expF)
open PolynomialBisection (zle_congr zle_scale_cancel)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalSignedComparison (lowerVolume upperVolume main_inequality_from_original_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "expData" => GaussianRealExponentialPositiveRepresentative.originalData

def shortExponent (r H U t s gp gm eu : PTm n) : ZT n :=
  ⟨r*H+r*s+r*U+two*r*gp+eu, r*t+two*r*gm⟩

def longExponent (r v H U gp gm el : PTm n) : ZT n :=
  ⟨v*H+two*r*gp, num 9*v*U+two*r*gm+el⟩

private theorem cleared_order (u v : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (normalize u D) (normalize v D)) :
    Γ ⊢[PRAAx] zle u v := by
  have upper := RationalValueBounds.upper_of_order _ _ zero one h
  have cleared := RationalRepresentedUpper.to_signed _ _ u v D D zero one
    (normalize_preserves_value u D hD) (normalize_preserves_value v D hD) upper
  apply zle_scale_cancel hD
  refine zle_congr ?_ ?_ cleared
  all_goals
    simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_add]
    ipra_simps
    ring

/-- A lower and an upper exponential bound on the same represented
squared covolume supply the two signed terminal rows at scale `D`. -/
theorem terminal_volumes_of_named_covolume (f : PR 2) (x D r v H U t s gp gm eu el : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (lower : Γ ⊢[PRAAx] realOrder expF f (expData (normalize (longExponent r v H U gp gm el) D)) x)
    (upper : Γ ⊢[PRAAx] realOrder f expF x (expData (normalize (shortExponent r H U t s gp gm eu) D))) :
    let b := shortExponent r H U t s gp gm eu
    Γ ⊢[PRAAx] upperVolume r H U t s b.pos b.neg gp gm eu ⋏
      lowerVolume r v H U b.pos b.neg gp gm el := by
  intro b
  have exponentOrder := cleared_order (longExponent r v H U gp gm el) b D hD
    (signed_exponential_reflects_rational_order _ _ (order_trans expF f expF _ x _ lower upper))
  refine .andI ?_ ?_
  · unfold upperVolume
    dsimp only [b, shortExponent]
    exact le_congr (by ipra_ring) (by ipra_ring) (le_refl ((r*H+r*s+r*U+two*r*gp+eu)+(r*t+two*r*gm)))
  · unfold lowerVolume
    simp only [longExponent, zle] at exponentOrder
    exact le_congr (.eqRefl _) (by ipra_ring) exponentOrder

/-- The original rank fraction and the same-covolume comparison give
the terminal main inequality after paying both rounding errors. -/
theorem main_inequality_of_named_covolume (f : PR 2) (x D r v H U t s gp gm eu el cutoff level : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hx : Γ ⊢[PRAAx] le one cutoff) (hb : Γ ⊢[PRAAx] le (num 5) level)
    (hcard : Γ ⊢[PRAAx] le ((two*(cutoff*cutoff)*level)*v) ((two*(cutoff*cutoff)*level+one)*r))
    (herror : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*U))
    (lower : Γ ⊢[PRAAx] realOrder expF f (expData (normalize (longExponent r v H U gp gm el) D)) x)
    (upper : Γ ⊢[PRAAx] realOrder f expF x (expData (normalize (shortExponent r H U t s gp gm eu) D))) :
    Γ ⊢[PRAAx] le t (s+num 11*U) := by
  have bounds := terminal_volumes_of_named_covolume f x D r v H U t s gp gm eu el hD lower upper
  exact main_inequality_from_original_rank hr hrv hx hb hcard herror bounds.andE₁ bounds.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNamedCovolumeComparison
