import IPRADerivations.Foundations.AutoDyadicRootAndFinitePartBudgets

/-! # Family-places and quadratic-domain valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` (no `pw`, no `ind`, strictly
`[propext, Quot.sound]`) for rescaled cleared-valuation sums, nonnegative
monic-lattice valuations, and scaled degree/bound products:
- `zle_neg_mul_of_eq_mul_sum_scale`
- `zle_neg_mul_zero_of_eq_mul_sum_scale`
- `zle_neg_mul_zero_of_nonneg`
- `zle_neg_mul_of_nonneg_right`
- `one_le_mul_of_le_one_left_right`
- `le_of_eq_scale_and_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.FamilyPlacesAndQuadraticDomainBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `h_deg * P ≐ S → -((h_deg * P) * v) = e * s → e * s ≤ B → -(S * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_eq_mul_sum_scale (h_deg P S e : PTm n) (v s B : ZT n)
    (hP : Γ ⊢[PRAAx] h_deg * P ≐ S)
    (heq : Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h_deg * P) * v)) (ZT.ofNat e * s))
    (hb : Γ ⊢[PRAAx] zle (ZT.ofNat e * s) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) B := by
  have h1 : Γ ⊢[PRAAx] zle (-(ZT.ofNat (h_deg * P) * v)) B :=
    IntOrder.zle_congr (ZT.toZ_eq heq).symm rfl hb
  exact le_congr
    (congrAdd (by simp only [ZT.ofNat]; exact congrAdd (congrMul hP (.eqRefl _)) (congrMul (.eqRefl _) (.eqRefl _))) (.eqRefl _))
    (congrAdd (.eqRefl _) (by simp only [ZT.ofNat]; exact congrAdd (congrMul hP (.eqRefl _)) (congrMul (.eqRefl _) (.eqRefl _))))
    h1

/-- `h_deg * P ≐ S → -((h_deg * P) * v) = e * s → e * s ≤ 0 → -(S * v) ≤ 0` in `ZT n`. -/
theorem zle_neg_mul_zero_of_eq_mul_sum_scale (h_deg P S e : PTm n) (v s : ZT n)
    (hP : Γ ⊢[PRAAx] h_deg * P ≐ S)
    (heq : Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h_deg * P) * v)) (ZT.ofNat e * s))
    (hb : Γ ⊢[PRAAx] zle (ZT.ofNat e * s) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) (ZT.ofNat zero) :=
  zle_neg_mul_of_eq_mul_sum_scale h_deg P S e v s (ZT.ofNat zero) hP heq hb

/-- `0 ≤ v → -(S * v) ≤ 0` in `ZT n` (constructive, via `mul_le_mul_left`). -/
theorem zle_neg_mul_zero_of_nonneg (S : PTm n) (v : ZT n)
    (h0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) (ZT.ofNat zero) := by
  have hle : Γ ⊢[PRAAx] le v.neg v.pos := by
    exact le_congr (by simp only [ZT.ofNat]; ipra_ring) (by simp only [ZT.ofNat]; ipra_ring) h0
  have hmul : Γ ⊢[PRAAx] le (S * v.neg) (S * v.pos) :=
    mul_le_mul_left S hle
  exact le_congr
    (by ipra_ring : Γ ⊢[PRAAx] S * v.neg ≐ (S * v.neg + zero * v.pos) + zero)
    (by ipra_ring : Γ ⊢[PRAAx] S * v.pos ≐ zero + (S * v.pos + zero * v.neg))
    hmul

/-- `0 ≤ v → 0 ≤ B → -(S * v) ≤ B` in `ZT n`. -/
theorem zle_neg_mul_of_nonneg_right (S : PTm n) (v B : ZT n)
    (h0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v)
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat zero) B) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * v)) B :=
  IntOrder.zle_trans (zle_neg_mul_zero_of_nonneg S v h0) hB

/-- `1 ≤ a → 1 ≤ b → a * b ≐ c → 1 ≤ c`. -/
theorem one_le_mul_of_le_one_left_right (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] a * b ≐ c) :
    Γ ⊢[PRAAx] le one c :=
  le_congr (.eqRefl one) hc (Common.one_le_mul a b ha hb)

/-- `h_deg * P ≐ S → h_deg * P ≤ T → S ≤ T`. -/
theorem le_of_eq_scale_and_le (h_deg P S T : PTm n)
    (hP : Γ ⊢[PRAAx] h_deg * P ≐ S) (hle : Γ ⊢[PRAAx] le (h_deg * P) T) :
    Γ ⊢[PRAAx] le S T :=
  le_congr hP (.eqRefl T) hle

#print axioms zle_neg_mul_of_eq_mul_sum_scale
#print axioms zle_neg_mul_zero_of_eq_mul_sum_scale
#print axioms zle_neg_mul_zero_of_nonneg
#print axioms zle_neg_mul_of_nonneg_right
#print axioms one_le_mul_of_le_one_left_right
#print axioms le_of_eq_scale_and_le

end LeanProofs.IPRA.Foundations.FamilyPlacesAndQuadraticDomainBudgets
