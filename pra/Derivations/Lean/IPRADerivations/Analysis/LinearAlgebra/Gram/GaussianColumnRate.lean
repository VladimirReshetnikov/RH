import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnCombination
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmColumnBudget

/-! # Add logarithm costs across a matrix of linear combinations

The input is a squared length, the coefficient size is unsquared.
At a common denominator D each exponential ceiling costs one tick.
The two copies of the coefficient size thus cost two rounding ticks. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.GaussianColumnTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed exact_bound embed_multiply)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalLogarithmRate (top bottom paid product under_weaken scalar_ceiling subst_top subst_bottom)
open TerminalRowGramHadamardSchedule (columnCaps column_caps_at subst_columnCaps)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C b k l D : PTm n} {r w t : ZT n}

def ceiling (D : PTm n) (a : ZT n) := normalize (ZT.ofNat (top D a)) (bottom D a)
def charge (w r : ZT n) :=
  (w + ZT.ofNat one) + (w + ZT.ofNat one) + (r + ZT.ofNat one)

ipra_subst ceiling [subst_normalize,ZT.subst_ofNat,subst_top,subst_bottom]
ipra_subst charge

theorem ceiling_spec (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sign (ceiling D a) ⋏ bounded (embed (ceiling D a)) (top D a) (bottom D a) := by
  have hb := (paid D a hd).andE₁.andE₂
  have rep := normalize_preserves_value (Γ := Γ) (ZT.ofNat (top D a)) _ hb
  refine .andI (nonnegative_of_representation _ _ _ hb rep) ?_
  ipra_rw [← zabs_ofNat (top D a)] using [subst_bounded]
  exact exact_bound hb rep

theorem charge_le (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] zle (charge w r) t) :
    Γ ⊢[PRAAx] rationalLE (multiply (multiply (ceiling D w) (ceiling D w)) (ceiling D r))
      (ceiling D t) := by
  have hw := paid D w hd
  have hr := paid D r hd
  have h := product hd hw hw
  have q := (ceiling_spec w hd).andE₂
  refine scalar_ceiling hd ?_ (under_weaken hd (product hd h hr) fit)
  ipra_rw [embed_multiply] using [subst_bounded]
  refine bounded_product _ _ _ _ _ _ h.andE₁.andE₂ hr.andE₁.andE₂ ?_ (ceiling_spec r hd).andE₂
  ipra_rw [embed_multiply] using [subst_bounded]
  exact bounded_product _ _ _ _ _ _ hw.andE₁.andE₂ hw.andE₁.andE₂ q q

theorem columns_at_rate (hd : Γ ⊢[PRAAx] le one D)
    (v : Γ ⊢[PRAAx] columnCaps one A b k zero (ceiling D r))
    (h : Γ ⊢[PRAAx] sizes C k l (ceiling D w))
    (fit : Γ ⊢[PRAAx] zle (charge w r) t) :
    Γ ⊢[PRAAx] columnCaps one (rightMap A C b k l) b l zero (ceiling D t) := by
  have bound := combinations v h (ceiling_spec r hd).andE₁
  have cmp := charge_le hd fit
  unfold columnCaps
  ipra_enter [hj] with [bound,cmp] using [subst_columnCaps,subst_rightMap,subst_multiply,subst_ceiling]
  exact transitive (column_caps_at _ _ _ _ _ _ _ bound hj) cmp

#print axioms ceiling_spec
#print axioms charge_le
#print axioms columns_at_rate

end LeanProofs.IPRA.Analysis.GaussianColumnTransfer
