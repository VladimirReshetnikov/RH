import IPRADerivations.Combinatorics.Catalan
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The convolution of central binomial coefficients

`∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i) = 4^k`.

This is the coefficient identity behind `(1 + x)^(-1/2)`: with `c_j = (−1)^j C(2j, j) / 4^j` it says
that the square of `∑ c_j x^j` is `∑ (−1)^k x^k = 1/(1 + x)`. It is the combinatorial input of the
square-root correction `S = (I + D)^(-1/2)` of an approximate isometry of lattices.

The proof uses no generating function and no reindexing `i ↦ k − i`. Write `a_i = C(2i, i)` and
`S_k` for the sum.

* `central_succ`: `(i + 1) · a_{i+1} = 2 (2i + 1) · a_i`, by `Catalan.cb_rec`.
* `conv_step`: `(k + 1) · S_{k+1} = 4 (k + 1) · S_k`. Split the weight `k + 1 = i + (k + 1 − i)` under
  the sum. In the part weighted by `i` drop the term `i = 0`, shift the index and apply the
  recurrence to the first factor. In the part weighted by `k + 1 − i` drop the last term and apply
  the recurrence to the second factor. The two parts add to `2 (2i + 1) + 2 (2 (k − i) + 1) = 4 (k + 1)`
  times the summand of `S_k`.
* `conv_open`, `central_convolution`, `conv_eq`: `S_k = 4^k`, by induction on `k`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Combinatorics.CentralBinomialConvolution

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial

variable {m : ℕ} {Γ : List (Fm PTm m)}

/-- `C(2i, i)`. -/
abbrev central (i : PTm m) : PTm m := binom (two * i) i

theorem central_congr {a b : PTm m} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] central a ≐ central b := by
  ipra_rw [h]

/-! ## The recurrence -/

/-- `(i + 1) · C(2i + 2, i + 1) = 2 (2i + 1) · C(2i, i)`. -/
theorem central_succ (i : PTm m) :
    Γ ⊢[PRAAx] succ i * central (succ i) ≐ two * (two * i + one) * central i :=
  (Catalan.cb_rec i).eqTrans (congrMul (congrMul (.eqRefl _) (succ_eq_add_one _)) (.eqRefl _))

/-! ## The summands -/

/-- `C(2i, i) · C(2(k − i), k − i)`; variables `0 = i`, `1 = k`. -/
abbrev cBody : PTm 2 := central (var 0) * central (monus (var 1) (var 0))
/-- The summand with the weight `i`. -/
abbrev uBody : PTm 2 := var 0 * cBody
/-- The summand with the weight `k − i`. -/
abbrev vBody : PTm 2 := monus (var 1) (var 0) * cBody
/-- The summand with the weight `2 (2i + 1)`. -/
abbrev pBody : PTm 2 := two * (two * var 0 + one) * cBody
/-- The summand with the weight `2 (2 (k − i) + 1)`. -/
abbrev qBody : PTm 2 := two * (two * monus (var 1) (var 0) + one) * cBody

theorem inst2_c (i k : PTm m) : inst2 cBody i k = central i * central (monus k i) := by simp [inst2]
theorem inst2_u (i k : PTm m) : inst2 uBody i k = i * (central i * central (monus k i)) := by
  simp [inst2]
theorem inst2_v (i k : PTm m) :
    inst2 vBody i k = monus k i * (central i * central (monus k i)) := by simp [inst2]
theorem inst2_p (i k : PTm m) :
    inst2 pBody i k = two * (two * i + one) * (central i * central (monus k i)) := by simp [inst2]
theorem inst2_q (i k : PTm m) :
    inst2 qBody i k = two * (two * monus k i + one) * (central i * central (monus k i)) := by
  simp [inst2]

/-- For `i ≤ K` the two weights add to `K`. -/
theorem weight_split {i K : PTm m} (h : Γ ⊢[PRAAx] lt i (succ K)) :
    Γ ⊢[PRAAx] inst2 (addBody uBody vBody) i K ≐ K * inst2 cBody i K := by
  rw [inst2_addBody, inst2_u, inst2_v, inst2_c]
  exact (add_mul _ _ _).eqSymm.eqTrans
    (congrMul (eq_add_of_le (Order.le_of_lt_succ h)).eqSymm (.eqRefl _))

/-- The part weighted by `i`, after the shift `i = j + 1`: the recurrence in the first factor. -/
theorem first_point (j k : PTm m) :
    Γ ⊢[PRAAx] inst2 (shiftBody uBody) j (succ k) ≐ inst2 pBody j k := by
  rw [inst2_shiftBody, inst2_u, inst2_p]
  exact (mul_assoc _ _ _).eqSymm.eqTrans
    ((congrMul (central_succ j) (central_congr (succ_monus_succ k j))).eqTrans (mul_assoc _ _ _))

/-- The part weighted by `k + 1 − i`, for `i ≤ k`: the recurrence in the second factor. -/
theorem second_point {i k : PTm m} (h : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] inst2 vBody i (succ k) ≐ inst2 qBody i k := by
  rw [inst2_v, inst2_q]
  ipra_rw [Common.monus_succ_of_le (Order.le_of_lt_succ h)]
  ipra_lc Groth.ι (Q.mk Γ (central i)) * natEq (central_succ (Γ := Γ) (monus k i))

/-- For `i ≤ k` the two new weights add to `4 (k + 1)`. -/
theorem total_point {i k : PTm m} (h : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] inst2 (addBody pBody qBody) i k ≐ num 4 * succ k * inst2 cBody i k := by
  rw [inst2_addBody, inst2_p, inst2_q, inst2_c]
  refine (add_mul _ _ _).eqSymm.eqTrans (congrMul ?_ (.eqRefl _))
  ipra_lc -4 * natEq (eq_add_of_le (Order.le_of_lt_succ h))

/-! ## The convolution -/

/-- `∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i)`. -/
abbrev conv (k : PTm m) : PTm m := ap2 (sumF cBody) (succ k) k

/-- `(k + 1) · S_{k+1} = 4 (k + 1) · S_k`. -/
theorem conv_step (k : PTm m) :
    Γ ⊢[PRAAx] succ k * conv (succ k) ≐ num 4 * succ k * conv k := by
  have split : Γ ⊢[PRAAx] ap2 (sumF (addBody uBody vBody)) (succ (succ k)) (succ k) ≐
      succ k * conv (succ k) := by
    refine sum_scale_bounded _ cBody _ _ _ _ ?_
    ipra_enter [hi]
    exact weight_split hi
  refine split.eqSymm.eqTrans ((sum_add uBody vBody _ _).eqTrans ?_)
  refine .eqTrans (congrAdd ?_ ?_) ((sum_add pBody qBody (succ k) k).eqSymm.eqTrans ?_)
  · refine (sum_shift _ _ _).eqTrans ?_
    rw [inst2_u]
    refine (congrAdd (zero_mul _) ?_).eqTrans (zero_add _)
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hi]
    exact first_point _ _
  · refine (sum_succ' _ _ _).eqTrans ?_
    rw [inst2_v]
    refine (congrAdd ?_ ((congrMul (monus_self _) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi]
    exact second_point hi
  · refine sum_scale_bounded _ cBody _ _ _ _ ?_
    ipra_enter [hi]
    exact total_point hi

/-- `∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i) = 4^k`; variable `0 = k`. -/
abbrev convFormula : Fm PTm 1 := conv (var 0) ≐ pw (num 4) (var 0)

theorem conv_open : ([] : List (Fm PTm 1)) ⊢[PRAAx] convFormula := by
  ipra_ind [subst_ap2]
  · refine (sum_singleton cBody zero).eqTrans ?_
    rw [inst2_c]
    ipra_rw! [monus_self, Catalan.cb_zero, pw_zero]
  · refine mul_eq_cancel_at (d := succ (var 0)) (c := var 0) (.eqRefl _) ((conv_step _).eqTrans ?_)
    refine (congrMul (.eqRefl _) (Prf.hyp0 : [convFormula] ⊢[PRAAx] convFormula)).eqTrans ?_
    ipra_rw! [pw_succ]

/-- **The convolution of central binomial coefficients.** -/
theorem central_convolution : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 convFormula :=
  closeUniv 1 conv_open

/-- The convolution at an arbitrary term, in an arbitrary context. -/
theorem conv_eq (k : PTm m) : Γ ⊢[PRAAx] conv k ≐ pw (num 4) k := by
  have h := inst (Γ := Γ) conv_open (![k] : Fin 1 → PTm m)
  simpa using h

#print axioms central_convolution
#print axioms conv_eq

end LeanProofs.IPRA.Combinatorics.CentralBinomialConvolution
