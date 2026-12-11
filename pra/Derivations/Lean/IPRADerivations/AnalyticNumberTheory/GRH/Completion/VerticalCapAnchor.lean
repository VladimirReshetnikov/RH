import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementModel

/-!
# The cap of the anchor family with its own bound of the rate

Notation of `VerticalAgreementModel`: `vertAnchor κ Kp lam (t,p,x) = lam(t,p,x)·anchorGerm κ(x) d`,
`d = Kp(x) ≐ anchorDegree R q`. `VerticalAgreementModel.anchor_germ_side` assumes `|κ(x)| ≤ R` with
the SAME `R` as in the degree equation, and caps the anchor germ on `|ζ| ≤ 2` by `Λ·3^(2R) ≤ Ah`.
On a vertical path the degree equation is shared with the window (`R` bounds the arguments
`a_i = v·b_i` of the whole window), so that cap carries `3^(2R)` with the `R` of the window into
the cap `Aq ≥ (Ag + Am + Ap)·Ah + 1` of the model side, and from there into every stage demand
(`stepDemand (Aw + Aq) d k`), also when the window and the two halves are capped by domination
(`VerticalCapSide`).

The cap of the anchor germ needs only a bound of the rate itself. Here the two roles are
separated: `|κ(x)| ≤ Rκ`, `Rκ ≤ R`.

## Results

* `anchor_germ_side_split`: `germSide (vertAnchor κ Kp lam) Kp D Ah E t k x` from `|κ(x)| ≤ Rκ`,
  `Rκ ≤ R`, `Kp(x) ≐ anchorDegree R q`, **`Λ·3^(2·Rκ) ≤ Ah`**, the bounds `Λ` of the two scalars,
  their compatibility and the payment `Λ·2^(E+2) ≤ 2^q`. For `Rκ = R` it is `anchor_germ_side`.

Not proved here (named hypotheses): all the displayed ones. Nothing is derived about the size of
the rate `κ(x)` of the actual vertical path; whether `Rκ` can be taken independent of the range of
the window is not determined here. The cap `3^(2·Rκ)` of `e^{κζ}` on the complex disk `|ζ| ≤ 2` is
of the true order in `|κ|`; no domination applies to this factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open AnchorGermOverlap (anchorDegree stepConstant)
open PoleSumAnchor (anchor_scaled_length anchor_scaled_cap)
open VerticalAgreementModel (germSide vertAnchor vert_anchor_at anchor_same_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The anchor family, with the cap from the bound of the rate alone**: `germSide` with
`Λ·3^(2·Rκ) ≤ Ah`, `|κ(x)| ≤ Rκ ≤ R`, `Kp(x) ≐ anchorDegree R q`. -/
theorem anchor_germ_side_split (κ Kp : PTm 1) (lam : PTm 3) (D : PR 3)
    (R Rk q Λ Ah E t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Rk one)
    (hRk : Γ ⊢[PRAAx] le Rk R)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q) (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (Rk*two)) Ah)
    (hlam : Γ ⊢[PRAAx] bounded (inst3 lam t (ap3 D t k x) x) Λ one)
    (hlam' : Γ ⊢[PRAAx] bounded (inst3 lam (succ t) k x) Λ one)
    (compat : Γ ⊢[PRAAx] inst3 lam (succ t) k x ≐
      qmul (inst3 lam t (ap3 D t k x) x) (stepConstant (inst1 κ x) (inst1 Kp x)))
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ E))) (unit q)) :
    Γ ⊢[PRAAx] germSide (vertAnchor κ Kp lam) Kp D Ah E t k x := by
  have hκR : Γ ⊢[PRAAx] bounded (inst1 κ x) R one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one hRk) hκ
  unfold germSide; simp only [vert_anchor_at]
  exact .andI (anchor_scaled_length _ _ _) (.andI (anchor_scaled_length _ _ _)
    (.andI (anchor_scaled_cap _ _ _ two Rk one (Rk*two) Λ Ah (le_refl one) hκ (by ipra_le!) hlam hAh)
      (.andI
        (anchor_scaled_cap _ _ _ two Rk one (Rk*two) Λ Ah (le_refl one) hκ (by ipra_le!) hlam' hAh)
        (anchor_same_overlap _ _ _ _ Λ R E q hR hκR hK hΛ hlam' hlam compat hq))))

#print axioms anchor_germ_side_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapAnchor
