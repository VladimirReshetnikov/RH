import IPRADerivations.Foundations.HeightBudgetsAndVolumeCancellation

/-! # Volume diagram covolume transfers and Hecke denominator reserves

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. Auxiliary completion tail bounds and covolume diagram transfers
   (`TerminalRateVolumeForms.auxiliary`,
   `TerminalRateVolumeDiagram.{convert,extend,without_projection}`).
2. Mesh-price target adjustment (`TerminalCorrectedPrice.adjust`).
3. Hecke rank bounds, small reserves, archimedean digit-cube payment, and total
   Hecke denominator budget settlement
   (`TerminalRateHeckeBudget.{rank_bounds,small,arch_paid,paid}`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.VolumeDiagramAndHeckeReserve

open_ipra
open _root_.LeanProofs.IPRA.Foundations.SignedPriceAccounting (zlt zle_cancel_pos_left)
open _root_.LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
  (rankFactor completionCost)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget jointVolumePrice_of_separate volumeCancellationTests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zlt_zero_of_one_le {w : PTm n} (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] zlt (ZT.ofNat zero) (ZT.ofNat w) := by
  unfold zlt
  ipra_zle sl hw

/-- Bound the auxiliary completion tail `monus A r * (b.short + b.gamma)` by
`completionCost N B ℓ r v` from `A ≤ v` and per-column short/gamma caps. -/
theorem auxiliary_completion_tail (b : HeightBudget n) (A N B ℓ r v : PTm n)
    (width : Γ ⊢[PRAAx] le A v)
    (norm : Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor N B * ℓ)))
    (height : Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus A r) * (b.short + b.gamma))
      (ZT.ofNat (completionCost N B ℓ r v)) := by
  have missing : Γ ⊢[PRAAx] le (monus A r) (monus v r) :=
    Order.monus_le_of_le_add (le_trans width (Common.le_add_monus _ _))
  unfold completionCost
  ipra_zle 𝔞 (monus A r) * zsl norm + 𝔞 (monus A r) * zsl height
    + 𝔞 ((rankFactor N B + one) * ℓ) * sl missing

/-- Convert a diagram covolume bound `R + E * O` to the main volume bound `W`
leaving `2 * r * ℓ` per `E * F` unit, canceling `F * F > 0` in pure `Foundations/`. -/
theorem convert_diagram_covolume (d : ZT n) (r K R O W E F f a A ℓ debit : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] le (F * F * (R + E * O)) (F * F * W + E * f * a * pw A (num 3)))
    (tight : Γ ⊢[PRAAx] le (K * f * a * pw A (num 3)) (two * ℓ * (F * F * F)))
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat (R + E * O) - ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat W - ZT.ofNat debit) + ZT.ofNat (E * F * (two * (r * ℓ)))) := by
  apply zle_cancel_pos_left (zlt_zero_of_one_le (Common.one_le_mul _ _ hF hF))
  ipra_zle 𝔞 (F * F) * zsl paid + 𝔞 (K * r) * sl rows + 𝔞 (E * r) * sl tight

/-- Enlarge a projected diagram covolume bound with rounding allowance `S + 2 * F`. -/
theorem extend_diagram_covolume (d : ZT n) (K r E F R O X debit S : PTm n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat (R + E * (O + F * X)) - ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat (R + E * (O + S + F * (X + two))) - ZT.ofNat debit)) := by
  ipra_zle zsl h + 𝔞 (K * r * E * (S + two * F))

/-- Weaken an unprojected diagram covolume bound to include a projection fee `F * X`. -/
theorem without_projection_covolume (d : ZT n) (K r E F R O debit X : PTm n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat (R + E * O) - ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * d)
      (ZT.ofNat (K * r) * (ZT.ofNat (R + E * (O + F * X)) - ZT.ofNat debit)) := by
  ipra_zle zsl h + 𝔞 (K * r * E * F * X)

/-- Assemble `volumeCancellationTests` from a diagram covolume bound, rounding
and tight-volume bounds, a long volume bound, index cap, and short/gamma height caps. -/
theorem volumeCancellationTests_of_diagram_and_heights
    (b : HeightBudget n)
    (A r v N base ℓ loss idx D E F S m a k c H J P Δ R O f A_log S_allow X : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] le (F * F * (R + E * (O + S_allow + F * (X + two))))
      (F * F * (m * (c * H + k * J)) + E * f * a * pw A_log (num 3)))
    (tight : Γ ⊢[PRAAx] le (D * f * a * pw A_log (num 3)) (two * ℓ * (F * F * F)))
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat (E * F) * b.covolume)
      (ZT.ofNat (D * r) * (ZT.ofNat (R + E * (O + F * X)) - ZT.ofNat (E * a * c * P))))
    (long : Γ ⊢[PRAAx] zle (ZT.ofNat (S * E * F) * b.volume + ZT.ofNat (D * v * m * k * Δ))
      (ZT.ofNat (S * E * F * v * (ℓ + loss))))
    (idx_le : Γ ⊢[PRAAx] zle b.index (ZT.ofNat idx))
    (width : Γ ⊢[PRAAx] le A v)
    (norm : Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor N base * ℓ)))
    (height : Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ)) :
    Γ ⊢[PRAAx] volumeCancellationTests b (monus A r) r v N base ℓ loss idx D E F S m a k c H J P Δ := by
  have ext := extend_diagram_covolume b.covolume D r E F R O X (E * a * c * P) S_allow paid
  have conv := convert_diagram_covolume b.covolume r D R (O + S_allow + F * (X + two))
    (m * (c * H + k * J)) E F f a A_log ℓ (E * a * c * P) hF rows tight ext
  have aux := auxiliary_completion_tail b A N base ℓ r v width norm height
  exact .andI (jointVolumePrice_of_separate conv long aux) idx_le

/-- Adjust a mesh-price target from scale `1` and surplus `δ` to scale `S ≥ 1`
after paying a finite correction bound `D * E ≤ S * F * δ` (`TerminalCorrectedPrice.adjust`). -/
theorem adjust_meshPriceTarget (S D F : PTm n) (v δ b A E : ZT n)
    (hs : Γ ⊢[PRAAx] le one S)
    (arch : Γ ⊢[PRAAx] zle (ZT.ofNat (one * F) * (v + δ - b) + ZT.ofNat (two * F)) (ZT.ofNat D * A))
    (finite : Γ ⊢[PRAAx] zle (ZT.ofNat D * E) (ZT.ofNat (S * F) * δ)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * F) * (v - b) + ZT.ofNat (two * F))
      (ZT.ofNat D * (ZT.ofNat S * A - E)) := by
  ipra_zle 𝔞 S * zsl arch + zsl finite + 𝔞 (two * F) * sl hs

/-- From `4 ≤ x`, `m ≤ x`, and `x^5 ≤ r`, the remaining rank `k = (r + 1) ∸ m`
satisfies `1 ≤ k` and `r ≤ 2 * k`. -/
theorem hecke_rank_bounds (x m r : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (hm : Γ ⊢[PRAAx] le m x)
    (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    let k := monus (succ r) m
    Γ ⊢[PRAAx] le one k ⋏ le r (two * k) := by
  intro k
  have square : Γ ⊢[PRAAx] le (num 4 * x) r :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two x).eqSymm (mul_le_mul_right x hx))
      (le_trans (pw_le_pw_exp (le_trans (Common.one_le_succ (num 3)) hx) (by ipra_le!)) hr)
  have rem := Common.le_add_monus (Γ := Γ) (succ r) m
  refine .andI ?_ ?_
  · dsimp only [k]
    ipra_le sl rem + sl square + sl hm + 3 * sl hx + 12
  · dsimp only [k]
    ipra_le 2 * sl rem + sl square + 2 * sl hm + 2 * sl hx + 10

/-- Small Hecke reserve bounds from a column budget `K * (100 * f * (x * b)) ≤ ℓ`. -/
theorem hecke_small_reserve (K T f m x b N ℓ : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hf : Γ ⊢[PRAAx] le one f) (hx : Γ ⊢[PRAAx] le one x)
    (hm : Γ ⊢[PRAAx] le (m * m) (num 4 * x))
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le N b)
    (col : Γ ⊢[PRAAx] le (K * (num 100 * f * (x * b))) ℓ) :
    Γ ⊢[PRAAx] le (K * b + one) ℓ ⋏ le (K * m * (num 10 * m * N * T)) (T * ℓ) := by
  have base : Γ ⊢[PRAAx] le (K * (num 100 * (x * b))) ℓ := by
    ipra_le! with [col, mul_le_mul_left (K * num 100 * x * b) hf]
  refine .andI ?_ ?_
  · ipra_le! with [base, Common.one_le_mul K b hK hb, mul_le_mul_left (K * b) hx]
  · ipra_le! with [mul_le_mul_left T base, mul_le_mul_left (K * num 10 * T) (Common.mul_le_mul hm hN)]

/-- Pay the archimedean Hecke term `K * m * (3 * (T * f * m * b * j^2)) ≤ 2 * T * ℓ`
from a digit bound `j * Z ≤ 3 * J`, reserve `100 * Z ≤ J`, and cube scaling
`K * f * (x * b) * J^3 = ℓ * Z^3`. -/
theorem hecke_arch_paid_of_digits (K T f m x b j Z J ℓ : PTm n)
    (hm : Γ ⊢[PRAAx] le (m * m) (num 4 * x))
    (hz : Γ ⊢[PRAAx] le one Z) (hJ : Γ ⊢[PRAAx] le (num 100 * Z) J)
    (digits : Γ ⊢[PRAAx] le (j * Z) (num 3 * J))
    (scale : Γ ⊢[PRAAx] K * f * (x * b) * (J * J * J) ≐ ℓ * (Z * Z * Z)) :
    Γ ⊢[PRAAx] le (K * m * (num 3 * (T * f * m * b * (j * j)))) (two * T * ℓ) := by
  have cost := Common.mul_le_mul (Common.mul_le_mul hm (Common.mul_le_mul digits digits)) hJ
  have paid := mul_le_mul_left (num 3 * K * T * f * b) cost
  have cube := congrMul (Prf.eqRefl (Γ := Γ) (num 108 * T)) scale
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 99))
  ipra_le! with [paid, cube]

/-- Combine rank, cubic unit, archimedean, and small Hecke reserves into the
total Hecke denominator budget under `100 * ℓ ≤ w`. -/
theorem hecke_total_paid (K T m r k A N ℓ w β : PTm n)
    (rank : Γ ⊢[PRAAx] le r (two * k)) (cost : Γ ⊢[PRAAx] le (K * m * k * β) (T * ℓ))
    (first : Γ ⊢[PRAAx] le (K * m * (num 3 * A)) (two * T * ℓ))
    (second : Γ ⊢[PRAAx] le (K * m * (num 10 * m * N * T)) (T * ℓ))
    (room : Γ ⊢[PRAAx] le (num 100 * ℓ) w) :
    Γ ⊢[PRAAx] le (K * m * (num 3 * A + r * β + (num 10 * m * N * T + k * (num 6 * β)))) (T * w) := by
  ipra_le! with [mul_le_mul_left (K * m * β) rank, cost, first, second, mul_le_mul_left T room]

#print axioms auxiliary_completion_tail
#print axioms convert_diagram_covolume
#print axioms extend_diagram_covolume
#print axioms without_projection_covolume
#print axioms volumeCancellationTests_of_diagram_and_heights
#print axioms adjust_meshPriceTarget
#print axioms hecke_rank_bounds
#print axioms hecke_small_reserve
#print axioms hecke_arch_paid_of_digits
#print axioms hecke_total_paid

end LeanProofs.IPRA.Foundations.VolumeDiagramAndHeckeReserve
