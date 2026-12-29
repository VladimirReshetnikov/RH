import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankSignedPrimeOrderBudget
import IPRADerivations.Foundations.SignedFloorBlockPriceBounds

/-! # General-rank `(r, v)` Gram-price cancellation and signed prime-order budgets

Generalizes `GramPriceCancellation` (`allowance`, `reduce_scale`, `rounding`, `compare`) from
`(r, v) = (1, 1)` to arbitrary rank and dimension `(r, v)` with `1 ≤ r` and `5 * v ≤ 6 * r`
(covering every balanced `r = v ≥ 1` and every admissible rank fraction
`(2 N² b) * v ≤ (2 N² b + 1) * r`), and connects it directly to:
- `SignedFloorBlockPriceBounds.signedBlockPrice` (`frame_lower_of_signedBlockPrice_aux`,
  `frame_lower_of_signedBlockPrice_balanced`), and
- `GeneralRankSignedPrimeOrderBudget` (`order_total_gram_budget_general`,
  `sample_gram_budget_of_centered_general`).

Placed strictly outside `GRH/` and outside `Analysis/LinearAlgebra/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation

open_ipra
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral netOrderBudgetGeneral
   orderTotalGeneral order_total_bound_general order_total_le_net_general
   retainedDiscountGeneral)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (primeSignedPrices)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor
  (signedBlockPrice signedBlockPrice_lower_balanced signedBlockPrice_lower_with_aux)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Arbitrary-`(r, v)` generalization of `GramPriceCancellation.allowance`. -/
def allowanceGeneral (r v K V D F P m a f G Q δ : PTm n) : PTm n :=
  K * (D * P * F * (v * G * m * Q + num 3 * r * V * f * a) + V * δ)

ipra_subst allowanceGeneral

theorem allowanceGeneral_mono_delta {r v K V D F P m a f G Q δ₁ δ₂ : PTm n}
    (hδ : Γ ⊢[PRAAx] le δ₁ δ₂) :
    Γ ⊢[PRAAx] le (allowanceGeneral r v K V D F P m a f G Q δ₁)
      (allowanceGeneral r v K V D F P m a f G Q δ₂) := by
  ipra_le [allowanceGeneral] 𝔞 (K * V) * sl hδ

/-- For `1 ≤ r` and `5 * v ≤ 6 * r`, `7 * r + 5 * v + 4 ≤ 16 * r`. -/
theorem five_six_rounding_lemma {r v : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (h56 : Γ ⊢[PRAAx] le (num 5 * v) (num 6 * r)) :
    Γ ⊢[PRAAx] le (num 7 * r + num 5 * v + num 4) (num 16 * r) := by
  refine .orE (lt_or_le r two) ?_ ?_
  · refine .orE (lt_or_le v two) ?_ ?_
    · have hr1' : (lt v two :: lt r two :: Γ) ⊢[PRAAx] le one r := hr1.wk.wk
      have hv_lt : (lt v two :: lt r two :: Γ) ⊢[PRAAx] le (succ v) two := Prf.hyp0
      ipra_le 9 * sl hr1' + 5 * sl hv_lt
    · have hr_lt : (le two v :: lt r two :: Γ) ⊢[PRAAx] le (succ r) two := Prf.hyp0.wk
      have h56' : (le two v :: lt r two :: Γ) ⊢[PRAAx] le (num 5 * v) (num 6 * r) := h56.wk.wk
      have hv2 : (le two v :: lt r two :: Γ) ⊢[PRAAx] le two v := Prf.hyp0
      refine false_of_comb (6 * sl hr_lt + sl h56' + 5 * sl hv2 + 3) ?_ (by znn) _
      zsimp
      simp only [two, one, num, Q.mk_succ, Q.mk_zero, Q.mk_mul, map_add, map_mul, map_one, map_zero]
      ring
  · have hr2 : (le two r :: Γ) ⊢[PRAAx] le two r := Prf.hyp0
    have h56' : (le two r :: Γ) ⊢[PRAAx] le (num 5 * v) (num 6 * r) := h56.wk
    ipra_le 3 * sl hr2 + sl h56' + 2

theorem rounding_general {r v V P E c m a b f : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (h56 : Γ ⊢[PRAAx] le (num 5 * v) (num 6 * r))
    (unit : Γ ⊢[PRAAx] le one (V * P * E * f * a))
    (count : Γ ⊢[PRAAx] le c f) (width : Γ ⊢[PRAAx] le (m * b) a) :
    Γ ⊢[PRAAx] le
      (V * P * E * (num 4 * r * c * a + num 3 * r * f * a + num 5 * v * m * f * b) + num 4)
      (V * P * E * (num 16 * r * f * a)) := by
  have hround := five_six_rounding_lemma hr1 h56
  ipra_le 𝔞 (V * P * E) *
    (𝔞 (num 4 * r * a) * sl count + 𝔞 (num 5 * v * f) * sl width + 𝔞 (f * a) * sl hround) +
    4 * sl unit

theorem reduce_scale_general {r v K V D F P S E k c m a f G Q X H l δ : PTm n}
    (pos : Γ ⊢[PRAAx] le one (P * F))
    (power : Γ ⊢[PRAAx] P ≐ k * S)
    (est : Γ ⊢[PRAAx] le (K * (V * D * P * F * r) * (S * c * E * a * l + E * m * X))
      (K * (V * D * P * F * r) * S * c * (m * H + num 4 * E * a * F) +
        E * S * F * allowanceGeneral r v K V D F P m a f G Q δ)) :
    Γ ⊢[PRAAx] le (K * V * D * (P * r * c * E * a * l + E * m * k * r * X))
      (K * V * D * P * r * c * (m * H + num 4 * E * a * F) +
        E * allowanceGeneral r v K V D F P m a f G Q δ) := by
  apply Common.mul_cancel_le pos
  unfold allowanceGeneral at est ⊢
  ipra_rw [power] at est
  ipra_rw [power]
  ipra_le 𝔞 k * sl est

/-- General-rank `(r, v)` Gram-lift-prime cancellation (`1 ≤ r`, `5 * v ≤ 6 * r`). -/
theorem compare_general {r v K V D F P S E k c m a b f G Q X H J l δ : PTm n}
    (lift frame : ZT n)
    (hr1 : Γ ⊢[PRAAx] le one r) (h56 : Γ ⊢[PRAAx] le (num 5 * v) (num 6 * r))
    (pos : Γ ⊢[PRAAx] le one (P * F))
    (unit : Γ ⊢[PRAAx] le one (V * P * E * f * a))
    (power : Γ ⊢[PRAAx] P ≐ k * S)
    (count : Γ ⊢[PRAAx] le c f) (width : Γ ⊢[PRAAx] le (m * b) a)
    (est : Γ ⊢[PRAAx] le (K * (V * D * P * F * r) * (S * c * E * a * l + E * m * X))
      (K * (V * D * P * F * r) * S * c * (m * H + num 4 * E * a * F) +
        E * S * F * allowanceGeneral r v K V D F P m a f G Q δ))
    (upper : Γ ⊢[PRAAx] zle
      (ZT.ofNat F * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V * (P * m * v) * k * J + F * (num 5 * (P * m * v) * V * E * (f * b) + num 4))))
    (lower : Γ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * F)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * F) * (frame - ZT.ofNat one))) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (V * E) * (⟨D * (k * r * m * X), δ⟩ : ZT n) +
        ZT.ofNat (D * F) * (lift + ZT.ofNat one)))
      (ZT.ofNat (D * (F * (V * E))) * (frame - ZT.ofNat one)) := by
  have red := reduce_scale_general pos power est
  have cost := rounding_general hr1 h56 unit count width
  ipra_zle [allowanceGeneral] sl red + 𝔞 (D * K) * zsl upper +
    𝔞 (D * V) * zsl lower + 𝔞 (D * K * F) * sl cost

/-- Derive the `lower` hypothesis of `compare_general` from `signedBlockPrice` with auxiliary
columns satisfying `K * m * k * J ≤ (E * F) * β`. -/
theorem frame_lower_of_signedBlockPrice_aux
    {P v r E F K Z m c H k J f a l : PTm n} {N_col β : ZT n}
    (hP : Γ ⊢[PRAAx] le one P) (hr1 : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hEF : Γ ⊢[PRAAx] le one (E * F)) (pad : Γ ⊢[PRAAx] le (num 3) Z)
    (short_paid : Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (m * (c * H + k * J) + E * (num 16 * f * a * F)) -
        ZT.ofNat (E * a * c * l))) N_col)
    (aux_paid : Γ ⊢[PRAAx] zle (ZT.ofNat (K * m * k * J)) (ZT.ofNat (E * F) * β)) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * F)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * F) * (signedBlockPrice P v r (E * F) Z N_col β - ZT.ofNat one)) := by
  have hblock := signedBlockPrice_lower_with_aux P v r (E * F) K Z N_col
    (ZT.ofNat (m * (c * H + k * J) + E * (num 16 * f * a * F)) - ZT.ofNat (E * a * c * l)) β
    hP hr1 hEF pad short_paid
  have hsub := eq_add_of_le hrv
  ipra_zle zsl hblock + 𝔞 (P * monus v r) * zsl aux_paid
    with -𝔞 (P * K * m * k * J) * natEq hsub

/-- Derive the `lower` hypothesis of `compare_general` for balanced rank `v = r`
(no auxiliary-column hypothesis on `β`). -/
theorem frame_lower_of_signedBlockPrice_balanced
    {P v r E F K Z m c H k J f a l : PTm n} {N_col β : ZT n}
    (hP : Γ ⊢[PRAAx] le one P) (hr1 : Γ ⊢[PRAAx] le one r) (hvr : Γ ⊢[PRAAx] v ≐ r)
    (hEF : Γ ⊢[PRAAx] le one (E * F)) (pad : Γ ⊢[PRAAx] le (num 3) Z)
    (short_paid : Γ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (m * (c * H + k * J) + E * (num 16 * f * a * F)) -
        ZT.ofNat (E * a * c * l))) N_col) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * F)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * F) * (signedBlockPrice P v r (E * F) Z N_col β - ZT.ofNat one)) := by
  have hblock := signedBlockPrice_lower_balanced P v r (E * F) K Z N_col
    (ZT.ofNat (m * (c * H + k * J) + E * (num 16 * f * a * F)) - ZT.ofNat (E * a * c * l)) β
    hP hr1 hEF pad (Order.le_of_eq hvr) short_paid
  ipra_zle zsl hblock with -𝔞 (P * K * m * k * J) * natEq hvr

/-- Arity-1 combination of `order_total_le_net_general` and `compare_general` at mesh `(B, L)`. -/
theorem order_total_gram_budget_general {Δ : List (Fm PTm 1)}
    {r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N : PTm 1}
    {principalBody selectionBody chargeRow lossBody : PTm 2}
    (lift frame : ZT 1)
    (hr1 : Δ ⊢[PRAAx] le one r) (h56 : Δ ⊢[PRAAx] le (num 5 * v) (num 6 * r))
    (pos : Δ ⊢[PRAAx] le one (P * fact L))
    (unit : Δ ⊢[PRAAx] le one (V * P * E * f * a))
    (power : Δ ⊢[PRAAx] P ≐ k * S)
    (count : Δ ⊢[PRAAx] le c f) (width : Δ ⊢[PRAAx] le (m * b) a)
    (hell : Δ ⊢[PRAAx] lt ell N)
    (paid_end : Δ ⊢[PRAAx] endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N)
    (est :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      Δ ⊢[PRAAx] le (K * (V * D * P * fact L * r) * (S * c * E * a * l + E * m * X))
        (K * (V * D * P * fact L * r) * S * c * (m * H + num 4 * E * a * fact L) +
          E * S * fact L * allowanceGeneral r v K V D (fact L) P m a f G Q δ))
    (upper : Δ ⊢[PRAAx] zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V * E * (f * b) + num 4))))
    (lower : Δ ⊢[PRAAx] zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one))) :
    Δ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat (V * E) *
          orderTotalGeneral D r v P k m R_rank t_steps ell a_level
            principalBody selectionBody chargeRow lossBody B L N +
        ZT.ofNat (D * (B * fact L)) * (lift + ZT.ofNat one)))
      (ZT.ofNat (D * ((B * fact L) * (V * E))) * (frame - ZT.ofNat one)) := by
  have hnet := order_total_le_net_general D r v P k m R_rank t_steps ell a_level
    principalBody selectionBody chargeRow lossBody B L N hell paid_end
  have hcmp := compare_general lift frame hr1 h56 pos unit power count width est upper lower
  ipra_zle [netOrderBudgetGeneral] 𝔞 (K * (V * E)) * zsl hnet + 𝔞 B * zsl hcmp

/-- End-to-end `PRAModel` `sampleBudgetAt`-shaped comparison from general-rank per-prime rows
and centered Gram-lift-prime hypotheses. -/
theorem sample_gram_budget_of_centered_general {M : PRAModel} {pt : M.V}
    (f_orders : ZT 2)
    (r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2)
    (lift frame : ZT 1)
    (hD : le one D ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P * fact L) ∈ theory M pt)
    (unit : le one (V * P * E * f * a) ∈ theory M pt)
    (power : (P ≐ k * S) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (paid_end : endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N ∈ theory M pt)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat D * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D r v P k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D r P k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt)
    (est :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (K * (V * D * P * fact L * r) * (S * c * E * a * l + E * m * X))
        (K * (V * D * P * fact L * r) * S * c * (m * H + num 4 * E * a * fact L) +
          E * S * fact L * allowanceGeneral r v K V D (fact L) P m a f G Q δ) ∈ theory M pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V * E * (f * b) + num 4))) ∈ theory M pt)
    (lower : zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    zle (ZT.ofNat K * (ZT.ofNat (V * E) * (primeSignedPrices f_orders B L).sum N (var 0) +
          ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * (V * E)) * (frame - ZT.ofNat one)) ∈ theory M pt := by
  have htot := order_total_bound_general f_orders D r v P k m R_rank t_steps ell a_level
    principalBody selectionBody chargeRow lossBody B L N hrows
  ipra_derive [hD, hr1, h56, pos, unit, power, count, width, hell, paid_end, htot, est, upper, lower]
  have hbud := order_total_gram_budget_general lift frame hr1 h56 pos unit power count width
    hell paid_end est upper lower
  apply IntOrder.zle_scale_cancel hD
  ipra_zle zsl hbud + 𝔞 (K * (V * E)) * zsl htot

#print axioms allowanceGeneral_mono_delta
#print axioms five_six_rounding_lemma
#print axioms rounding_general
#print axioms reduce_scale_general
#print axioms compare_general
#print axioms frame_lower_of_signedBlockPrice_aux
#print axioms frame_lower_of_signedBlockPrice_balanced
#print axioms order_total_gram_budget_general
#print axioms sample_gram_budget_of_centered_general

end LeanProofs.IPRA.Analysis.GeneralRankGramPriceCancellation
