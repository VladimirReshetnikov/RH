import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Foundations.SignedFloor

/-! # Signed logarithm numerators from finite rational bounds

Given a positive fraction and a denominator D for a logarithmic
budget, round the upper endpoint of the Robin interval upwards at
scale D. For fractions below one, use the lower endpoint for the
reciprocal and negate before rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval
  (hiN hiD loN loD hiD_pos loD_pos)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds zceil_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def choose (i : PTm n) (x y : ZT n) :=
  ZT.ofNat i*x + (ZT.ofNat one - ZT.ofNat i)*y

def rounded (a b K D : PTm n) :=
  choose (monus one (monus a b))
    (zceil (-(ZT.ofNat (loN b a K * D))) (loD b a K))
    (zceil (ZT.ofNat (hiN a b K * D)) (hiD a b K))

private theorem select_zero (x y : ZT n) {i : PTm n} (h : Γ ⊢[PRAAx] i ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq y (choose i x y) := by
  apply ZT.derive
  simp only [choose, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, natEq h]
  ipra_simps
  ring

private theorem select_one (x y : ZT n) {i : PTm n} (h : Γ ⊢[PRAAx] i ≐ one) :
    Γ ⊢[PRAAx] ZT.eq x (choose i x y) := by
  apply ZT.derive
  simp only [choose, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_ofNat, natEq h]
  ipra_simps
  ring

private theorem rounds_up (u : ZT n) {v : PTm n} (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] zle u (zceil u v * ZT.ofNat v) := by
  have h := (zceil_bounds u v hv).andE₁
  ipra_zle zsl h

theorem under_rounded (K : PTm n) {a b D : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under a b D (rounded a b K D) := by
  ipra_cases (lt_or_le b a) as [gt,le] with [ha,hb,hD]
  · have sel : _ ⊢[PRAAx] monus one (monus a b) ≐ zero := Common.one_le_monus_of_lt b a gt
    have hd := Common.one_le_of_pos (hiD_pos hb (le_of_lt gt) K)
    exact under_congr hD (.eqRefl _) (.eqRefl _) (.eqRefl _) (select_zero _ _ sel)
      (under_of_robin_ge_one a b K D _ hb (le_of_lt gt) hD (rounds_up _ hd))
  · have sel := Common.monus_one_of_zero (a := monus a b) le
    have hd := Common.one_le_of_pos (loD_pos ha le K)
    exact under_congr hD (.eqRefl _) (.eqRefl _) (.eqRefl _) (select_one _ _ sel)
      (under_of_robin_le_one a b K D _ ha le hD (rounds_up _ hd))

theorem rounded_nonpositive (K D : PTm n) {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (rounded a b K D) (ZT.ofNat zero) := by
  have hd := Common.one_le_of_pos (loD_pos ha hab K)
  have low := zceil_le (-(ZT.ofNat (loN b a K * D))) (ZT.ofNat zero) _ hd
    (by ipra_zle 𝔞 (loN b a K * D))
  have sel := Common.monus_one_of_zero (a := monus a b) hab
  have e : Γ ⊢[PRAAx] ZT.eq (zceil (-(ZT.ofNat (loN b a K * D))) (loD b a K))
      (rounded a b K D) := select_one _ _ sel
  apply zle_of_comb (zsl low) _ (nn_zsl low)
  have he := ZT.toZ_eq e
  rw [← he]
  rfl

theorem under_refined (K : PTm n) {a b D r : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] le one (D*r)) :
    Γ ⊢[PRAAx] under a b (D*r) (ZT.ofNat r * rounded a b K D) := by
  apply change_scale hD hr (under_rounded K ha hb hD)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

theorem strict_of_gap {a b D U V : PTm n} {z : ZT n}
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] under a b D z)
    (gap : Γ ⊢[PRAAx] lt (top D z*V) (U*bottom D z)) :
    Γ ⊢[PRAAx] lt (a*V) (U*b) := by
  have cmp := fits _ _ _ _ hD h
  have g := Order.mul_lt_mul_right h.andE₁.andE₂ gap
  apply Order.lt_of_mul_lt_mul_right (c := bottom D z)
  exact lt_of_le_of_lt (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right V cmp))
    (lt_congr (.eqRefl (top D z*V*b)) (by ipra_ring) g)

#print axioms under_rounded
#print axioms rounded_nonpositive
#print axioms under_refined
#print axioms strict_of_gap

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
