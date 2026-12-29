import IPRADerivations.Foundations.BezoutScheduleAndSeparationBounds

/-! # Single-query slack, tolerance scaling, and height payment monotonicity

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting small general arithmetic lemmas used by the single-query
root-product ↔ determinant bound bridge and row-Gram metric chaining at
arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.SingleQuerySlackAndRankBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `succ K = K + 1`. -/
theorem slack_succ_eq_add_one (K : PTm n) : Γ ⊢[PRAAx] succ K ≐ K + one := by
  ipra_ring

/-- Strip outer additive zeros from an inequality `0 + a ≤ b + 0`. -/
theorem le_strip_outer_zeros (a b : PTm n) (h : Γ ⊢[PRAAx] le (zero + a) (b + zero)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (by ipra_ring) (by ipra_ring) h

/-- Positivity of a triple product `d * m * S`. -/
theorem triple_pos_mul (d m S : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (d * m * S) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ hd hm) hS

/-- Left-monotonicity of scaling a root-product tolerance bound `D ≤ T`. -/
theorem root_tolerance_scale_le (V D T : PTm n) (hDT : Γ ⊢[PRAAx] le D T) :
    Γ ⊢[PRAAx] le (V * D) (V * T) :=
  mul_le_mul_left V hDT

/-- Monotonicity of a single-cap logarithm payment bound in the error factor `err`. -/
theorem single_cap_pay_mono (D E u m S err err' : PTm n)
    (herr : Γ ⊢[PRAAx] le err err')
    (hpay : Γ ⊢[PRAAx] le (D + E * u) (((m * S) * err) * u)) :
    Γ ⊢[PRAAx] le (D + E * u) (((m * S) * err') * u) :=
  le_trans hpay (mul_le_mul_right u (mul_le_mul_left (m * S) herr))

/-- Positivity of a row-Gram block scale `b * h`. -/
theorem gram_row_block_pos (b h : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (b * h) :=
  Common.one_le_mul _ _ hb hh

/-- Positivity of the powered denominator `V^S` whenever `1 ≤ V`. -/
theorem signedArchimedean_pow_pos (V S : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (pw V S) :=
  pw_one_le hV S

#print axioms slack_succ_eq_add_one
#print axioms le_strip_outer_zeros
#print axioms triple_pos_mul
#print axioms root_tolerance_scale_le
#print axioms single_cap_pay_mono
#print axioms gram_row_block_pos
#print axioms signedArchimedean_pow_pos

end LeanProofs.IPRA.Foundations.SingleQuerySlackAndRankBounds
