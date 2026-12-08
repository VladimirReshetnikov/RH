import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentOrder

/-!
# The exponent of the kernel against the sampled logarithm at the two cuts

The kernel of Newman's method has the exponent parameters `κ = (p + 2·d)/d` and `λ = l/d`. The
point `w` of the unit circle has `Re w = σ/D ≥ 0`, and the vertex next to `1 + w/X` has the real
index `a = realIndex X b w`. For an anchor `a₀/b` left of the vertex put `δ = a - a₀`
(`displacement X b w a₀`). Two cuts are treated:

* the far cut, with an anchor `a₀/b ≤ 1 + 1/V`;
* the window cut, with an anchor `a₀/b ≤ 3/4`.

At a cut `t` with the sampled logarithm `A/F`, `far_order` and `window_order` derive the order
condition of `PrimeWindowTowerExponentOrder.cut_conditions`,
`(κ·s + (2·κ + λ))·s ≤ 2·(δ/b)·log t + 4`, `s = 2·Re w`, from

    far:     4·κ ≤ X,   λ·X + X² ≤ A/F ≤ 2·V;
    window:  4·κ ≤ X,   λ·X ≤ A/F + 2,   4·X ≤ A/F.

The parameter `l` is defined from the sample of the logarithm of one integer `L` at one stage `c₀`:
`shiftTop X d c₀ L = ⌊d·log L/X⌋`, so that `λ·X ≤ log L` (`shift_top_le`). The stage of the
logarithm in the sampled exponent is a different one; the change of the stage costs at most `2`
(`PrimeWindowTowerExponentReading.log_restage`), and this is paid by the slack in the conditions:

* `far_shift`: `λ·X + X² ≤ log t` for `t ≥ 2^W·L` and `2·X² + 4 ≤ W`;
* `window_shift`: `λ·X ≤ log t + 2` for `t ≥ L`;
* `log_large`: `4·X ≤ log t` for `t ≥ 2^(8·X)`.

`far_cut_conditions` and `window_cut_conditions` put these together: the four conditions on the
sampled exponent hold for every `l` with `λ·X ≤ log L` under the inequalities

    far:     4·(p + 2·d) ≤ X·d,  2·X² + 4 ≤ W,  2^W·L ≤ t ≤ 2^B,  B ≤ 2·V,  6·B + 4 ≤ circleRadius;
    window:  4·(p + 2·d) ≤ X·d,  2^(8·X) ≤ t,   L ≤ t ≤ 2^B,                6·B + 4 ≤ circleRadius.

They do not depend on the precision `v` of the exponential.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded qnegative)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeWindowTowerExponentOrder
open PrimeWindowTowerExponentReading
open PrimeWindowTowerKernelCircle (circleRadius realExponent)
open PrimeWindowTowerTailAbsorption (tailExponent)
open PrimeWindowTowerTransferRounding
open PrimeWindowTowerTransferVertex (real_index_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The displacement -/

/-- The displacement `δ = a - a₀` of the real index of the vertex from the anchor. -/
def displacement (X b w a₀ : PTm n) : PTm n := monus (realIndex X b w) a₀

theorem displacement_eq (X b w a₀ : PTm n) (h : Γ ⊢[PRAAx] le a₀ (realIndex X b w)) :
    Γ ⊢[PRAAx] realIndex X b w ≐ a₀+displacement X b w a₀ := eq_add_of_le h

/-- The displacement is at most `3·b`. -/
theorem displacement_le (X b w a₀ : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (displacement X b w a₀) (num 3*b) :=
  Order.monus_le_of_le_add (le_trans (real_index_le X b w hX hb hu) (le_add_left _ a₀))

/-- `b·(1 + Re w/X) ≤ a`, with cleared denominators. -/
theorem real_index_above (X b w : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hu : Γ ⊢[PRAAx] unitCircle w)
    (sign : Γ ⊢[PRAAx] le (reNeg w) (rePos w)) :
    Γ ⊢[PRAAx] le (b*(X*rawDen w)+b*realTop w) ((X*rawDen w)*realIndex X b w) := by
  have da := real_division (Γ := Γ) X b w hX
  have e₁ := natEq (real_numerator_eq X b w hX hu)
  have e₂ := natEq da.andE₁
  have e₃ := natEq (real_top_eq w sign)
  have h : Γ ⊢[PRAAx] le (b*circleDen X w+b*realTop w) (circleDen X w*realIndex X b w) := by
    ipra_le sl da.andE₂+1 with e₁+e₂-𝔞 b*e₃
  exact h

theorem real_top_le (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (realTop w) (rawDen w) :=
  Order.monus_le_of_le_add (re_upper w hu)

/-! ## The order at a cut -/

section Order

variable (p l d X V b a₀ δ σ D A F : PTm n)

/-- **The order condition at the far cut.** -/
theorem far_order (hX : Γ ⊢[PRAAx] le one X) (hV : Γ ⊢[PRAAx] le one V)
    (hσ : Γ ⊢[PRAAx] le σ D)
    (disp : Γ ⊢[PRAAx] le (b*(X*D)+b*σ) ((X*D)*(a₀+δ)))
    (anchor : Γ ⊢[PRAAx] le (a₀*V) (b*succ V))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (shift : Γ ⊢[PRAAx] le ((l*X+(X*X)*d)*F) (d*A))
    (top : Γ ⊢[PRAAx] le A ((two*V)*F)) :
    Γ ⊢[PRAAx] le ((two*σ*(p+two*d)+(two*p+num 4*d+l)*D)*(two*σ)*(F*b))
      ((two*(A*δ)+num 4*(F*b))*(d*(D*D))) := by
  apply Common.mul_cancel_le (positive_product _ _ hX hV)
  ipra_le 2*𝔞 A*𝔞 d*𝔞 D*(𝔞 V*sl disp+𝔞 X*𝔞 D*sl anchor)+2*𝔞 b*𝔞 d*𝔞 D^2*𝔞 X*sl top+
    2*𝔞 V*𝔞 σ*𝔞 D*𝔞 b*sl shift+
    𝔞 X*𝔞 V*𝔞 F*𝔞 b*(𝔞 X*𝔞 d*𝔞 σ*sl hσ+sl curvature*𝔞 σ*(𝔞 σ+𝔞 D))

/-- **The order condition at the window cut.** -/
theorem window_order (hX : Γ ⊢[PRAAx] le one X)
    (hσ : Γ ⊢[PRAAx] le σ D)
    (disp : Γ ⊢[PRAAx] le (b*(X*D)+b*σ) ((X*D)*(a₀+δ)))
    (anchor : Γ ⊢[PRAAx] le (num 4*a₀) (num 3*b))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (shift : Γ ⊢[PRAAx] le ((l*X)*F) (d*A+two*(d*F)))
    (large : Γ ⊢[PRAAx] le ((num 4*X)*F) A) :
    Γ ⊢[PRAAx] le ((two*σ*(p+two*d)+(two*p+num 4*d+l)*D)*(two*σ)*(F*b))
      ((two*(A*δ)+num 4*(F*b))*(d*(D*D))) := by
  apply Common.mul_cancel_le (positive_product _ _ Common.one_le_two hX)
  ipra_le 𝔞 A*𝔞 d*𝔞 D*(4*sl disp+𝔞 X*𝔞 D*sl anchor)+
    𝔞 X*𝔞 b*𝔞 d*𝔞 D*(sl large*𝔞 D+4*𝔞 X*𝔞 F*sl hσ)+
    8*𝔞 F*𝔞 b*𝔞 d*𝔞 D*(𝔞 D*sl hX+sl hσ)+4*𝔞 σ*𝔞 D*𝔞 b*sl shift+
    2*𝔞 X*𝔞 F*𝔞 b*(𝔞 X*𝔞 d*𝔞 σ*sl hσ+sl curvature*𝔞 σ*(𝔞 σ+𝔞 D))

/-- The radius condition from `δ ≤ 3·b` and `log t ≤ B`. -/
theorem radius_condition (R B : PTm n) (hδ : Γ ⊢[PRAAx] le δ (num 3*b))
    (top : Γ ⊢[PRAAx] le A (B*F)) (hR : Γ ⊢[PRAAx] le (num 6*B+num 4) R) :
    Γ ⊢[PRAAx] le (two*(A*δ)+num 4*(F*b)) (R*(F*b)) := by
  ipra_le 2*𝔞 A*sl hδ+6*𝔞 b*sl top+𝔞 F*𝔞 b*sl hR

end Order

/-! ## The parameter `l` -/

/-- The parameter `l = ⌊d·log L/X⌋`, with the logarithm sampled at the stage `c₀`. -/
def shiftTop (X d c₀ L : PTm n) : PTm n := quo (d*logTop c₀ L) (X*logBottom c₀ L)

ipra_subst shiftTop [quo]

/-- `λ·X ≤ log L`. -/
theorem shift_top_le (X d c₀ L : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (shiftTop X d c₀ L*(X*logBottom c₀ L)) (d*logTop c₀ L) :=
  le_congr (mul_comm _ _) (.eqRefl _)
    (Division.mul_quo_le
      (Common.pos_of_one_le (positive_product _ _ hX (log_bottom_positive c₀ L))))

/-- `λ·X + X/d ≥ log L`: the parameter is the largest with `shift_top_le`. -/
theorem shift_top_next (X d c₀ L : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (d*logTop c₀ L) (succ (shiftTop X d c₀ L)*(X*logBottom c₀ L)) := by
  have dm := div_mod_at (x := d*logTop c₀ L)
    (Common.pos_of_one_le (positive_product _ _ hX (log_bottom_positive (Γ := Γ) c₀ L)))
  unfold shiftTop
  ipra_le sl dm.andE₂+1 with natEq dm.andE₁

section Shift

variable (l d X c c₀ L t : PTm n)

/-- **The condition on `λ` at the far cut.** -/
theorem far_shift (W : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L))
    (hW : Γ ⊢[PRAAx] le (two*(X*X)+num 4) W) (ht : Γ ⊢[PRAAx] le (pw two W*L) t) :
    Γ ⊢[PRAAx] le ((l*X+(X*X)*d)*logBottom c t) (d*logTop c t) := by
  have window := log_window_lower c t L W hL ht
  have stage := log_restage c₀ c L hL
  have hc := log_bottom_positive (Γ := Γ) c L
  have h₀ := log_bottom_positive (Γ := Γ) c₀ L
  apply Common.mul_cancel_le
    (positive_product _ _ Common.one_le_two (positive_product _ _ h₀ hc))
  ipra_le 𝔞 d*𝔞 (logBottom c₀ L)*sl window+2*𝔞 d*𝔞 (logBottom c t)*sl stage+
    2*𝔞 (logBottom c t)*𝔞 (logBottom c L)*sl hl+
    𝔞 d*𝔞 (logBottom c₀ L)*𝔞 (logBottom c L)*𝔞 (logBottom c t)*sl hW

/-- **The condition on `λ` at the window cut.** -/
theorem window_shift (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L)) (ht : Γ ⊢[PRAAx] le L t) :
    Γ ⊢[PRAAx] le ((l*X)*logBottom c t) (d*logTop c t+two*(d*logBottom c t)) := by
  have mono := log_monotone c L t hL ht
  have stage := log_restage c₀ c L hL
  have hc := log_bottom_positive (Γ := Γ) c L
  have h₀ := log_bottom_positive (Γ := Γ) c₀ L
  apply Common.mul_cancel_le (positive_product _ _ h₀ hc)
  ipra_le 𝔞 d*𝔞 (logBottom c₀ L)*sl mono+𝔞 d*𝔞 (logBottom c t)*sl stage+
    𝔞 (logBottom c t)*𝔞 (logBottom c L)*sl hl

/-- `4·X ≤ log t` for `t ≥ 2^(8·X)`. -/
theorem log_large (ht : Γ ⊢[PRAAx] le (pw two (num 8*X)) t) :
    Γ ⊢[PRAAx] le ((num 4*X)*logBottom c t) (logTop c t) := by
  have window := log_window_lower c t one (num 8*X) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) ht)
  have hc := log_bottom_positive (Γ := Γ) c one
  apply Common.mul_cancel_le (positive_product _ _ Common.one_le_two hc)
  ipra_le sl window+2*𝔞 (logTop c one)*𝔞 (logBottom c t)

end Shift

/-! ## The conditions at the two cuts -/

section Cuts

variable (p l d X w v t b a₀ c₀ L B : PTm n)

/-- **The conditions of the absorption at the far cut.** The anchor is `a₀/b ≤ 1 + 1/V`, the cut
is `t ≥ 2^W·L`. -/
theorem far_cut_conditions (V W : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V) (hL : Γ ⊢[PRAAx] le one L)
    (hu : Γ ⊢[PRAAx] unitCircle w) (sign : Γ ⊢[PRAAx] le (reNeg w) (rePos w))
    (below : Γ ⊢[PRAAx] le a₀ (realIndex X b w))
    (anchor : Γ ⊢[PRAAx] le (a₀*V) (b*succ V))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (hl : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L))
    (hW : Γ ⊢[PRAAx] le (two*(X*X)+num 4) W) (ht : Γ ⊢[PRAAx] le (pw two W*L) t)
    (htB : Γ ⊢[PRAAx] le t (pw two B)) (hBV : Γ ⊢[PRAAx] le B (two*V))
    (hR : Γ ⊢[PRAAx] le (num 6*B+num 4) (circleRadius p l d)) :
    let e := tailExponent v t (displacement X b w a₀) b
    (Γ ⊢[PRAAx] bounded e (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded (qadd e (point e)) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded (qadd (qadd e (point e)) (realExponent p l d w)) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] positive (qnegative (qadd (qadd e (point e)) (realExponent p l d w)))) := by
  intro e
  let δ := displacement X b w a₀
  let c := exponentStage v t δ b
  have ht1 : Γ ⊢[PRAAx] le one t :=
    le_trans (positive_product _ _ (pw_one_le Common.one_le_two W) hL) ht
  have top := log_top_le c t B htB
  have disp := le_congr (.eqRefl _)
    (congrMul (.eqRefl (X*rawDen w)) (displacement_eq X b w a₀ below))
    (real_index_above X b w hX hu sign)
  exact cut_conditions p l d w v t δ b hd ht1 hb sign
    (radius_condition b δ _ _ (circleRadius p l d) B (displacement_le X b w a₀ hX hb hu) top hR)
    (far_order p l d X V b a₀ δ (realTop w) (rawDen w) (logTop c t) (logBottom c t) hX hV
      (real_top_le w hu) disp anchor curvature (far_shift l d X c c₀ L t W hL hl hW ht)
      (le_trans top (mul_le_mul_right _ hBV)))

/-- **The conditions of the absorption at the window cut.** The anchor is `a₀/b ≤ 3/4`, the cut is
`t ≥ L`. -/
theorem window_cut_conditions (hX : Γ ⊢[PRAAx] le one X) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le one b) (hL : Γ ⊢[PRAAx] le one L)
    (hu : Γ ⊢[PRAAx] unitCircle w) (sign : Γ ⊢[PRAAx] le (reNeg w) (rePos w))
    (below : Γ ⊢[PRAAx] le a₀ (realIndex X b w))
    (anchor : Γ ⊢[PRAAx] le (num 4*a₀) (num 3*b))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d))
    (hl : Γ ⊢[PRAAx] le (l*(X*logBottom c₀ L)) (d*logTop c₀ L))
    (ht : Γ ⊢[PRAAx] le L t) (large : Γ ⊢[PRAAx] le (pw two (num 8*X)) t)
    (htB : Γ ⊢[PRAAx] le t (pw two B))
    (hR : Γ ⊢[PRAAx] le (num 6*B+num 4) (circleRadius p l d)) :
    let e := tailExponent v t (displacement X b w a₀) b
    (Γ ⊢[PRAAx] bounded e (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded (qadd e (point e)) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] bounded (qadd (qadd e (point e)) (realExponent p l d w)) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] positive (qnegative (qadd (qadd e (point e)) (realExponent p l d w)))) := by
  intro e
  let δ := displacement X b w a₀
  let c := exponentStage v t δ b
  have top := log_top_le c t B htB
  have disp := le_congr (.eqRefl _)
    (congrMul (.eqRefl (X*rawDen w)) (displacement_eq X b w a₀ below))
    (real_index_above X b w hX hu sign)
  exact cut_conditions p l d w v t δ b hd (le_trans hL ht) hb sign
    (radius_condition b δ _ _ (circleRadius p l d) B (displacement_le X b w a₀ hX hb hu) top hR)
    (window_order p l d X b a₀ δ (realTop w) (rawDen w) (logTop c t) (logBottom c t) hX
      (real_top_le w hu) disp anchor curvature (window_shift l d X c c₀ L t hL hl ht)
      (log_large X c t large))

end Cuts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerExponentCut
