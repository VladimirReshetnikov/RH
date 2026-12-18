import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGeometryProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteCap
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoverUnits

/-! An exact reduction of the product test when both auxiliary
fractions equal one. The rounding reserve is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount.Geometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (pw_one_base)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (top bottom)
open RationalPositiveCover (scalar_one_parts)
open RationalPrimeValuation (absoluteCap)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {Γ : List (Fm PTm 1)} (g : Geometry) (d u : PTm 1)

def threshold := zfloor g.available g.weight - ZT.ofNat (succ (two+two+u*(two+two)))

def unitTest (A B v : PTm 1) :=
  absoluteCap A B v (top d (g.threshold u)) (bottom d (g.threshold u))

private theorem cancel_units {x a y c : PTm 1} (b : PTm 1)
    (hx : Γ ⊢[PRAAx] x ≐ a) (hy : Γ ⊢[PRAAx] y ≐ one) (hc : Γ ⊢[PRAAx] c ≐ one) :
    Γ ⊢[PRAAx] x*b*pw (y*c) u ≐ a*b := by
  have e := (congrMul hy hc).eqTrans (one_mul _)
  ipra_rw [e,pw_one_base u,hx]
  ipra_ring

theorem unit_test_iff (b : Radii) (q v A B : PTm 1)
    (hb : Γ ⊢[PRAAx] b.selectedNum ≐ A ⋏ b.selectedDen ≐ B ⋏ b.shortNum ≐ one ⋏ b.shortDen ≐ one)
    (hq : Γ ⊢[PRAAx] q ≐ scalarOne) :
    (Γ ⊢[PRAAx] g.productTest (b.enclosure q v d u) d) ↔
    (Γ ⊢[PRAAx] g.unitTest d u A B v) := by
  have ha := hb.andE₁
  have hc := hb.andE₂.andE₂.andE₁
  have he := hb.andE₂.andE₂.andE₂
  have parts : Γ ⊢[PRAAx] zabs (numeratorOf q) ≐ one ⋏ denominatorOf q ≐ one := by
    ipra_rw [hq] using [subst_zabs,subst_numeratorOf,subst_denominatorOf]
    exact scalar_one_parts
  let z := g.threshold u
  have left := congrMul (cancel_units u (zabs (numeratorOf v)) ha hc parts.andE₁)
    (.eqRefl (bottom d z))
  have right := congrMul (.eqRefl (top d z)) (cancel_units u (denominatorOf v) hb.andE₂.andE₁ he parts.andE₂)
  exact ⟨le_congr left right,le_congr left.eqSymm right.eqSymm⟩

#print axioms unit_test_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount.Geometry
