import IPRADerivations.Probability.TruncationEstimate
import IPRADerivations.Core.SumTactics

/-!
# The Vitali truncation estimate and bounded convergence

Packet: `probability/expected_value_ipra_2026-11-16`, `paper/sections/12_convergence.tex`, Theorem `thm:vitali`
("Effective convergence in probability plus effective uniform integrability of `(X_n)` and the limit `X` implies
effective `L¹` convergence"), whose proof uses `lem:truncation` "with separate tail bounds for `X_n` and `X`":
`|X_n − X| ≤ |X_n − X| 1_{|X_n| ≤ K, |X| ≤ K} + |X_n| 1_{|X_n| > K} + |X| 1_{|X| > K}`; and Corollary
`cor:bounded-convergence`: "Directly, `E|X_n − X| ≤ η + 2M P(|X_n − X| > η)`".

For a finite weighted law with weights `w(i, x)`, the distance `d = |X_n − X|`, the sizes `a = |X_n|`, `b = |X|`
with `d ≤ a + b`, and bodies `e₁, e₂, e₃` that are `1` on `{d > η}`, `{a > K}`, `{b > K}` (in particular the
indicators):

* `vitali_pt`: `w d ≤ η w + 2K w e₁ + w a e₂ + w b e₃`, using the separate tail bounds
  `a ≤ K + a e₂` and `b ≤ K + b e₃` when `d > η`;
* `vitali`: `Σ w d ≤ η Σ w + 2K Σ w e₁ + Σ w a e₂ + Σ w b e₃`, i.e.
  `E|X_n − X| ≤ η + 2K P(|X_n − X| > η) + E[|X_n| 1_{|X_n|>K}] + E[|X| 1_{|X|>K}]`: the two uniform-integrability
  tails and the convergence-in-probability term control the `L¹` distance;
* `bounded_convergence` (`cor:bounded-convergence`): if `a, b ≤ M` then `Σ w d ≤ η Σ w + 2M Σ w e₁`.

The division by the total weight and the refinement argument for effective names are not derived (as for
`TruncationEstimate`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.VitaliEstimate

open_ipra
open LeanProofs.IPRA.Probability.TruncationEstimate (le_cap_add_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- The pointwise Vitali inequality, using separate bounds for the two tails. -/
theorem vitali_pt {w d a b η K e₁ e₂ e₃ : PTm n}
    (hd : Γ ⊢[PRAAx] le d (a + b))
    (h₁ : Γ ⊢[PRAAx] lt η d ⟶ (e₁ ≐ one))
    (h₂ : Γ ⊢[PRAAx] lt K a ⟶ (e₂ ≐ one))
    (h₃ : Γ ⊢[PRAAx] lt K b ⟶ (e₃ ≐ one)) :
    Γ ⊢[PRAAx] le (w * d) (η * w + two * K * (w * e₁) + w * (a * e₂) + w * (b * e₃)) := by
  refine .orE (lt_or_le η d) ?_ ?_
  · have E := natEq (Prf.impE h₁.wk Prf.hyp0)
    have hd' := hd.wk (ψ := lt η d)
    have ha := le_cap_add_tail (h₂.wk (ψ := lt η d))
    have hb := le_cap_add_tail (h₃.wk (ψ := lt η d))
    ipra_le 𝔟 η * 𝔟 w + 𝔟 w * (sl hd' + sl ha + sl hb) using
      linear_combination 2 * 𝔟 K * 𝔟 w * E
  · have hdη : (le d η :: Γ) ⊢[PRAAx] le d η := Prf.hyp0
    ipra_le 𝔟 w * sl hdη + 2 * 𝔟 K * (𝔟 w * 𝔟 e₁) + 𝔟 w * (𝔟 a * 𝔟 e₂) + 𝔟 w * (𝔟 b * 𝔟 e₃)

section Sums

variable (w d a b e₁ e₂ e₃ : PTm 2)

/-- The invariant at the length `J`. -/
abbrev VInv (η K J x : PTm n) : Fm PTm n :=
  le (ap2 (sumF (w * d)) J x)
    (η * ap2 (sumF w) J x + two * K * ap2 (sumF (w * e₁)) J x + ap2 (sumF (w * (a * e₂))) J x +
      ap2 (sumF (w * (b * e₃))) J x)

theorem vitali_base (η K x : PTm n) : Γ ⊢[PRAAx] VInv w d a b e₁ e₂ e₃ η K zero x := by
  ipra_sum_unfold!

theorem vitali_step {η K J x : PTm n}
    (hpt : Γ ⊢[PRAAx] le (inst2 w J x * inst2 d J x)
      (η * inst2 w J x + two * K * (inst2 w J x * inst2 e₁ J x) +
        inst2 w J x * (inst2 a J x * inst2 e₂ J x) + inst2 w J x * (inst2 b J x * inst2 e₃ J x)))
    (ih : Γ ⊢[PRAAx] VInv w d a b e₁ e₂ e₃ η K J x) :
    Γ ⊢[PRAAx] VInv w d a b e₁ e₂ e₃ η K (succ J) x := by
  ipra_sum_unfold! with [ih, hpt]

theorem vitali_guard {η K J N x : PTm n}
    (hJ : Γ ⊢[PRAAx] le (succ J) N)
    (hd : Γ ⊢[PRAAx] lt J N ⟶ le (inst2 d J x) (inst2 a J x + inst2 b J x))
    (h₁ : Γ ⊢[PRAAx] lt J N ⟶ (lt η (inst2 d J x) ⟶ (inst2 e₁ J x ≐ one)))
    (h₂ : Γ ⊢[PRAAx] lt J N ⟶ (lt K (inst2 a J x) ⟶ (inst2 e₂ J x ≐ one)))
    (h₃ : Γ ⊢[PRAAx] lt J N ⟶ (lt K (inst2 b J x) ⟶ (inst2 e₃ J x ≐ one)))
    (ih : Γ ⊢[PRAAx] le J N ⟶ VInv w d a b e₁ e₂ e₃ η K J x) :
    Γ ⊢[PRAAx] VInv w d a b e₁ e₂ e₃ η K (succ J) x :=
  vitali_step w d a b e₁ e₂ e₃
    (vitali_pt (Prf.impE hd hJ) (Prf.impE h₁ hJ) (Prf.impE h₂ hJ) (Prf.impE h₃ hJ))
    (Prf.impE ih (le_trans (le_succ_self J) hJ))

theorem vitali_all {η K N x : PTm n}
    (hd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 d (var 0) (Syn.shift x)) (inst2 a (var 0) (Syn.shift x) + inst2 b (var 0) (Syn.shift x))))
    (h₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift η) (inst2 d (var 0) (Syn.shift x)) ⟶ (inst2 e₁ (var 0) (Syn.shift x) ≐ one))))
    (h₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift K) (inst2 a (var 0) (Syn.shift x)) ⟶ (inst2 e₂ (var 0) (Syn.shift x) ≐ one))))
    (h₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift K) (inst2 b (var 0) (Syn.shift x)) ⟶ (inst2 e₃ (var 0) (Syn.shift x) ≐ one)))) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift N) ⟶
      VInv w d a b e₁ e₂ e₃ (Syn.shift η) (Syn.shift K) (var 0) (Syn.shift x)) := by
  refine qfIndAllUpTo N (le_QF _ _) ?_ ?_
  · simpa [VInv] using vitali_base (Γ := Γ) w d a b e₁ e₂ e₃ η K x
  · simp [VInv]
    exact .impI (vitali_step w d a b e₁ e₂ e₃
      (vitali_pt (.impE hd.allOpen.wk.wk Prf.hyp0) (.impE h₁.allOpen.wk.wk Prf.hyp0)
        (.impE h₂.allOpen.wk.wk Prf.hyp0) (.impE h₃.allOpen.wk.wk Prf.hyp0)) Prf.hyp1)

/-- `thm:vitali`, finite core: `Σ w d ≤ η Σ w + 2K Σ w e₁ + Σ w a e₂ + Σ w b e₃`, the sums over `i < N`. -/
theorem vitali {η K N x : PTm n}
    (hd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 d (var 0) (Syn.shift x)) (inst2 a (var 0) (Syn.shift x) + inst2 b (var 0) (Syn.shift x))))
    (h₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift η) (inst2 d (var 0) (Syn.shift x)) ⟶ (inst2 e₁ (var 0) (Syn.shift x) ≐ one))))
    (h₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift K) (inst2 a (var 0) (Syn.shift x)) ⟶ (inst2 e₂ (var 0) (Syn.shift x) ≐ one))))
    (h₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift K) (inst2 b (var 0) (Syn.shift x)) ⟶ (inst2 e₃ (var 0) (Syn.shift x) ≐ one)))) :
    Γ ⊢[PRAAx] VInv w d a b e₁ e₂ e₃ η K N x := by
  exact .impE (by simpa [VInv] using Prf.allE N (vitali_all w d a b e₁ e₂ e₃ hd h₁ h₂ h₃)) (le_refl N)

end Sums

/-! ## Bounded convergence -/

/-- `cor:bounded-convergence`: with `|X_n|, |X| ≤ M` (`a, b ≤ M`), `Σ w d ≤ η Σ w + 2M Σ w e₁`. -/
theorem bounded_convergence (w d a b e₁ : PTm 2) {η M N x : PTm n}
    (hd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 d (var 0) (Syn.shift x)) (inst2 a (var 0) (Syn.shift x) + inst2 b (var 0) (Syn.shift x))))
    (h₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (Syn.shift η) (inst2 d (var 0) (Syn.shift x)) ⟶ (inst2 e₁ (var 0) (Syn.shift x) ≐ one))))
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 a (var 0) (Syn.shift x)) (Syn.shift M)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 b (var 0) (Syn.shift x)) (Syn.shift M))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (w * d)) N x) (η * ap2 (sumF w) N x + two * M * ap2 (sumF (w * e₁)) N x) := by
  ipra_sum_lin [hi]
  have v := vitali_pt (w := inst2 w (var 0) (Syn.shift x)) (e₂ := zero) (e₃ := zero)
    (hd.allOpen.wk.impE hi) (h₁.allOpen.wk.impE hi)
    (.impI (le_lt_absurd _ (ha.allOpen.wk.impE hi).wk Prf.hyp0))
    (.impI (le_lt_absurd _ (hb.allOpen.wk.impE hi).wk Prf.hyp0))
  ipra_le! with [v] using [Syn.shift]

end LeanProofs.IPRA.Probability.VitaliEstimate
