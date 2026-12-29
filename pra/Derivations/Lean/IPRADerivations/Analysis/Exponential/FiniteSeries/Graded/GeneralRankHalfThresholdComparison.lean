import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.HalfThresholdComparison
import IPRADerivations.Foundations.SignedCeilingRowBounds

/-! # General-rank `(r, v)` half-threshold credits and row comparisons

Generalizes `HalfThresholdCredit.repeated_half_credit` and
`HalfThresholdComparison.{rowAllowance,rowDiscount,selected_comparison,discounted_comparison,comparison_of_index}`
from `(r, v) = (1, 1)` to arbitrary rank and dimension `(r, v)` with `r ≤ v`:
1. `repeated_half_credit_with_excess`: keeps the `(v ∸ r) * k * (e * L * k) * U` residual
   explicit with no sign assumption on `U`.
2. `repeated_half_credit_general`: drops that residual when `0 ≤ U`.
3. `rowAllowanceGeneral` / `rowDiscountGeneral` and exact `(1, 1)` compatibility theorems
   `rowAllowanceGeneral_one_eq` and `rowDiscountGeneral_one_eq`.
4. `selected_comparison_general`, `discounted_comparison_general`,
   `selected_leastRow_comparison_general`, `discounted_leastRow_comparison_general`,
   and `comparison_of_index_general`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor
  (leastRow repeated_negative_credit_general zceil_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Arbitrary-`(r, v)` version of `repeated_half_credit` retaining the `(v ∸ r)` unit residual. -/
theorem repeated_half_credit_with_excess {L H F G Y A D P r v : PTm n}
    (k e i E C : PTm n) (s : ZT n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one P) (hrv : Γ ⊢[PRAAx] le r v)
    (hp : Γ ⊢[PRAAx] P ≐ k * F)
    (split : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G) (ZT.ofNat A + ZT.ofNat k * U))
    (paid : Γ ⊢[PRAAx] ZT.eq T (ZT.ofNat L * halfThreshold L H F G Y)) :
    let X := ZT.ofNat two * (ZT.ofNat (e * L * P * r) * T) - ZT.ofNat two * ZT.ofNat (e * L * i)
    let B := ZT.ofNat L * (s + ZT.ofNat (v * k * (e * L * k)) * U)
    let o := leastRow D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) *
        (ZT.ofNat P * (o - ZT.ofNat one) + ZT.ofNat (two * e * i) + s +
          ZT.ofNat (monus v r * k * (e * L * k)) * U) +
        ZT.ofNat (e * k * r * succ Y))
      (ZT.ofNat (two * H * e * k * r * L * (A + two * F))) := by
  intro X B o
  have cost := half_threshold_credit hL hH hF split paid
  have h := zceil_bounds (ZT.ofNat D * (X - B - ZT.ofNat E) - ZT.ofNat C) (D * (L * P))
    (Common.one_le_mul _ _ hD (Common.one_le_mul _ _ hL hP))
  have hsub := eq_add_of_le hrv
  apply IntOrder.zle_scale_cancel (Common.one_le_mul _ _ hD hL)
  ipra_zle [o, leastRow, X, B]
    𝔞 (two * H) * (zsl h.andE₂ + 𝔞 (D * E + C + one)) + 𝔞 (D * e * L * k * r) * zsl cost
    with -𝔞 (two * H * D * two * e * L * r) * ZT.toZ Γ T * natEq hp +
      𝔞 (two * H * D * L * k * (e * L * k)) * ZT.toZ Γ U * natEq hsub

/-- Arbitrary-`(r, v)` version of `repeated_half_credit` with `r ≤ v` and `0 ≤ U`. -/
theorem repeated_half_credit_general {L H F G Y A D P r v : PTm n}
    (k e i E C : PTm n) (s : ZT n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one P) (hrv : Γ ⊢[PRAAx] le r v)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (hp : Γ ⊢[PRAAx] P ≐ k * F)
    (split : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G) (ZT.ofNat A + ZT.ofNat k * U))
    (paid : Γ ⊢[PRAAx] ZT.eq T (ZT.ofNat L * halfThreshold L H F G Y)) :
    let X := ZT.ofNat two * (ZT.ofNat (e * L * P * r) * T) - ZT.ofNat two * ZT.ofNat (e * L * i)
    let B := ZT.ofNat L * (s + ZT.ofNat (v * k * (e * L * k)) * U)
    let o := leastRow D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) *
        (ZT.ofNat P * (o - ZT.ofNat one) + ZT.ofNat (two * e * i) + s) +
        ZT.ofNat (e * k * r * succ Y))
      (ZT.ofNat (two * H * e * k * r * L * (A + two * F))) := by
  intro X B o
  have hex := repeated_half_credit_with_excess k e i E C s hL hH hF hD hP hrv hp split paid
  ipra_zle [o, leastRow, X, B] zsl hex + 𝔞 (two * H * (monus v r * k * (e * L * k))) * zsl hU

def rowAllowanceGeneral (r H P k L a c : PTm n) : PTm n :=
  two * H * (k * r * L * a + (two * P * r * L + one) * c)

def rowDiscountGeneral (r v H P k b i R s J : PTm n) : PTm n :=
  two * H * (two * i + v * R * s + P * r * J) + k * r * b

ipra_subst rowAllowanceGeneral
ipra_subst rowDiscountGeneral

theorem rowAllowanceGeneral_one_eq (H P k L a c : PTm n) :
    Γ ⊢[PRAAx] rowAllowanceGeneral one H P k L a c ≐ rowAllowance H P k L a c := by
  unfold rowAllowanceGeneral rowAllowance
  ipra_ring

theorem rowDiscountGeneral_one_eq (H P k b i R s J : PTm n) :
    Γ ⊢[PRAAx] rowDiscountGeneral one one H P k b i R s J ≐ rowDiscount H P k b i R s J := by
  unfold rowDiscountGeneral rowDiscount
  ipra_ring

variable {o : ZT n} {H P F k L a b i R s J c : PTm n}

theorem selected_comparison_general {r v S : PTm n} (hP : Γ ⊢[PRAAx] le one P)
    (power : Γ ⊢[PRAAx] P ≐ k * F) (scale : Γ ⊢[PRAAx] S ≐ P * s)
    (on : Γ ⊢[PRAAx] c ≐ one) (other : Γ ⊢[PRAAx] J ≐ zero)
    (bound : Γ ⊢[PRAAx] zle
      (ZT.ofNat (two * H) *
        (ZT.ofNat P * (o - ZT.ofNat one) + ZT.ofNat (two * P * i) +
          ZT.ofNat (v * R) * ZT.ofNat S) +
        ZT.ofNat (P * k * r * succ b))
      (ZT.ofNat (two * H * P * k * r * L * (a + two * F)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o + ZT.ofNat (rowDiscountGeneral r v H P k b i R s J))
      (ZT.ofNat (rowAllowanceGeneral r H P k L a c)) := by
  apply IntOrder.zle_scale_cancel hP
  ipra_zle [rowDiscountGeneral, rowAllowanceGeneral] zsl bound + 𝔞 (P * k * r)
    with 𝔞 (two * H * P * (two * P * r * L + one)) * natEq on +
      𝔞 (two * H * P * two * r * L) * natEq power +
      𝔞 (two * H * v * R) * natEq scale -
      𝔞 (two * H * P * P * r) * natEq other

theorem discounted_comparison_general (r v a c : PTm n) (power : Γ ⊢[PRAAx] P ≐ k * F)
    (loss : Γ ⊢[PRAAx] b ≐ two * F * H * J)
    (bound : Γ ⊢[PRAAx] zle (o + ZT.ofNat (two * i + v * R * s + two * P * r * J))
      (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o + ZT.ofNat (rowDiscountGeneral r v H P k b i R s J))
      (ZT.ofNat (rowAllowanceGeneral r H P k L a c)) := by
  ipra_zle [rowDiscountGeneral] 𝔞 (two * H) * zsl bound +
    𝔞 (rowAllowanceGeneral r H P k L a c)
    with 𝔞 (two * H * r * J) * natEq power - 𝔞 (k * r) * natEq loss

/-- Direct scale-`2H` comparison for an active `leastRow` row at arbitrary `(r, v)` with `r ≤ v`. -/
theorem selected_leastRow_comparison_general {L H F G A D P r v S : PTm n}
    (k i E C R s J b c : PTm n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one P) (hrv : Γ ⊢[PRAAx] le r v)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (power : Γ ⊢[PRAAx] P ≐ k * F) (scale : Γ ⊢[PRAAx] S ≐ P * s)
    (on : Γ ⊢[PRAAx] c ≐ one) (other : Γ ⊢[PRAAx] J ≐ zero)
    (split : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G) (ZT.ofNat A + ZT.ofNat k * U))
    (paid : Γ ⊢[PRAAx] ZT.eq T (ZT.ofNat L * halfThreshold L H F G b)) :
    let X := ZT.ofNat two * (ZT.ofNat (P * L * P * r) * T) - ZT.ofNat two * ZT.ofNat (P * L * i)
    let B := ZT.ofNat L * (ZT.ofNat (v * R) * ZT.ofNat S + ZT.ofNat (v * k * (P * L * k)) * U)
    let o := leastRow D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o + ZT.ofNat (rowDiscountGeneral r v H P k b i R s J))
      (ZT.ofNat (rowAllowanceGeneral r H P k L A c)) := by
  intro X B o
  exact selected_comparison_general hP power scale on other
    (repeated_half_credit_general k P i E C (ZT.ofNat (v * R) * ZT.ofNat S)
      hL hH hF hD hP hrv hU power split paid)

/-- Direct scale-`2H` comparison for an inactive `leastRow` row at arbitrary `(r, v, e)`. -/
theorem discounted_leastRow_comparison_general {L H F P D : PTm n}
    (r v e k i E C a b s J R S c : PTm n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (power : Γ ⊢[PRAAx] P ≐ k * F) (loss : Γ ⊢[PRAAx] b ≐ two * F * H * J)
    (hT : Γ ⊢[PRAAx] ZT.eq T (-ZT.ofNat J)) (hs : Γ ⊢[PRAAx] S ≐ P * s) :
    let X := ZT.ofNat two * (ZT.ofNat (P * L * P * r) * T) - ZT.ofNat two * ZT.ofNat (P * L * i)
    let B := ZT.ofNat L * (ZT.ofNat (v * R) * ZT.ofNat S + ZT.ofNat (v * k * (e * L * k)) * U)
    let o := leastRow D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o + ZT.ofNat (rowDiscountGeneral r v H P k b i R s J))
      (ZT.ofNat (rowAllowanceGeneral r H P k L a c)) := by
  intro X B o
  exact discounted_comparison_general r v a c power loss
    (repeated_negative_credit_general r v e k i E C s J R S hL hP hD hU hT hs)

/-- Replace two copies of the integral index with a multiple of the original loss. -/
theorem comparison_of_index_general {r v t : PTm n}
    (index : Γ ⊢[PRAAx] le (num 9 * k * t * b) (two * H * (i + c)))
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o + ZT.ofNat (rowDiscountGeneral r v H P k b i R s J))
      (ZT.ofNat (rowAllowanceGeneral r H P k L a c))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two * H) * o +
      ZT.ofNat (two * H * (v * R * s + P * r * J) + k * (r + num 18 * t) * b))
      (ZT.ofNat (two * H * (k * r * L * a + (two * P * r * L + num 3) * c))) := by
  ipra_zle [rowDiscountGeneral, rowAllowanceGeneral] zsl bound + 𝔞 two * sl index

#print axioms repeated_half_credit_with_excess
#print axioms repeated_half_credit_general
#print axioms rowAllowanceGeneral_one_eq
#print axioms rowDiscountGeneral_one_eq
#print axioms selected_comparison_general
#print axioms discounted_comparison_general
#print axioms selected_leastRow_comparison_general
#print axioms discounted_leastRow_comparison_general
#print axioms comparison_of_index_general

end LeanProofs.IPRA.Analysis.GradedExponential
