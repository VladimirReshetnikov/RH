import IPRADerivations.Combinatorics.BinomialIdentities

/-!
# The convolution of central binomial coefficients

`∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i) = 4^k`.

This is the coefficient identity behind `(1 + x)^(-1/2)`: with `c_j = (−1)^j C(2j, j) / 4^j` it says
that the square of `∑ c_j x^j` is `∑ (−1)^k x^k = 1/(1 + x)`. It is the combinatorial input of the
square-root correction `S = (I + D)^(-1/2)` of an approximate isometry of lattices.

The proof uses no generating function and no reindexing `i ↦ k − i`. Write `a_i = C(2i, i)` and
`S_k` for the sum.

* `central_succ`: `(i + 1) · a_{i+1} = 2 (2i + 1) · a_i`, from `n! = k! (n − k)! C(n, k)`.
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
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' mul_cancel)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)

variable {m : ℕ} {Γ : List (Fm PTm m)}

/-- `C(2i, i)`. -/
abbrev central (i : PTm m) : PTm m := binom (two * i) i

private abbrev centralBody : PTm 2 := central (var 0)

private theorem inst2_central (i x : PTm m) : inst2 centralBody i x = central i := by simp [inst2]

theorem central_congr {a b : PTm m} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] central a ≐ central b := by
  have c := congrInst2 centralBody h (.eqRefl (zero : PTm m))
  rwa [inst2_central, inst2_central] at c

/-! ## The recurrence -/

/-- `(i + 1) · C(2i + 2, i + 1) = 2 (2i + 1) · C(2i, i)`. -/
theorem central_succ (i : PTm m) :
    Γ ⊢[PRAAx] succ i * central (succ i) ≐ two * (two * i + one) * central i := by
  have hN₁ : Γ ⊢[PRAAx] two * i ≐ i + i := by ipra_ring
  have hN₂ : Γ ⊢[PRAAx] two * succ i ≐ succ i + succ i := by ipra_ring
  have e₁ := binom_eq (k := i) (le_of_eq_add (d := i) hN₁)
  have e₂ := binom_eq (k := succ i) (le_of_eq_add (d := succ i) hN₂)
  have g₁ : Γ ⊢[PRAAx] fact (monus (two * i) i) ≐ fact i :=
    congrAp2 factF ((congrMonus hN₁ (.eqRefl _)).eqTrans (add_monus' _ _)) (.eqRefl _)
  have g₂ : Γ ⊢[PRAAx] fact (monus (two * succ i) (succ i)) ≐ fact (succ i) :=
    congrAp2 factF ((congrMonus hN₂ (.eqRefl _)).eqTrans (add_monus' _ _)) (.eqRefl _)
  have t : Γ ⊢[PRAAx] fact (two * succ i) ≐ fact (succ (succ (two * i))) :=
    congrAp2 factF (by ipra_ring) (.eqRefl _)
  refine mul_eq_cancel_at (d := succ i) (c := i) (.eqRefl _)
    (mul_cancel (D := fact i * fact i) (pos_mul (fact_pos _) (fact_pos _)) ?_)
  refine withEq e₁ fun f₁ => withEq e₂ fun f₂ => withEq g₁ fun f₃ => withEq g₂ fun f₄ =>
    withEq t fun f₅ => withEq (fact_succ (Γ := Γ) (succ (two * i)) zero) fun f₆ =>
    withEq (fact_succ (Γ := Γ) (two * i) zero) fun f₇ =>
    withEq (fact_succ (Γ := Γ) i zero) fun f₈ => ?_
  apply deriveNat; ipra_simps
  set F := Groth.ι (Q.mk Γ (fact i))
  set FS := Groth.ι (Q.mk Γ (fact (succ i)))
  set c := Groth.ι (Q.mk Γ (central i))
  set c' := Groth.ι (Q.mk Γ (central (succ i)))
  set x := Groth.ι (Q.mk Γ i)
  linear_combination (-(FS + F * (x + 1)) * c') * f₈ - FS * c' * f₄ - f₂ + f₅ + f₆ + (2 * x + 2) * f₇ +
    (2 * x + 1) * (2 * x + 2) * f₁ + F * c * (2 * x + 1) * (2 * x + 2) * f₃

/-! ## Three ring steps over arbitrary terms -/

private theorem assoc_step {a b c d X X' : PTm m} (r : Γ ⊢[PRAAx] a * b ≐ c * d)
    (x : Γ ⊢[PRAAx] X ≐ X') : Γ ⊢[PRAAx] a * (b * X) ≐ c * (d * X') := by
  refine withEq r fun f₁ => withEq x fun f₂ => ?_
  ipra_lc Groth.ι (Q.mk Γ X) * f₁ + Groth.ι (Q.mk Γ c) * Groth.ι (Q.mk Γ d) * f₂

private theorem comm_step {a b c d Y : PTm m} (r : Γ ⊢[PRAAx] a * b ≐ c * d) :
    Γ ⊢[PRAAx] a * (Y * b) ≐ c * (Y * d) := by
  refine withEq r fun f₁ => ?_
  ipra_lc Groth.ι (Q.mk Γ Y) * f₁

private theorem total_step {i j k C : PTm m} (h : Γ ⊢[PRAAx] k ≐ i + j) :
    Γ ⊢[PRAAx] two * (two * i + one) * C + two * (two * j + one) * C ≐ num 4 * succ k * C := by
  refine withEq h fun f => ?_
  ipra_lc -(4 * Groth.ι (Q.mk Γ C)) * f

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
  exact assoc_step (central_succ j) (central_congr (succ_monus_succ k j))

/-- The part weighted by `k + 1 − i`, for `i ≤ k`: the recurrence in the second factor. -/
theorem second_point {i k : PTm m} (h : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] inst2 vBody i (succ k) ≐ inst2 qBody i k := by
  rw [inst2_v, inst2_q]
  have e := Common.monus_succ_of_le (Order.le_of_lt_succ h)
  exact (congrMul e (congrMul (.eqRefl _) (central_congr e))).eqTrans
    (comm_step (central_succ (monus k i)))

/-- For `i ≤ k` the two new weights add to `4 (k + 1)`. -/
theorem total_point {i k : PTm m} (h : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] inst2 (addBody pBody qBody) i k ≐ num 4 * succ k * inst2 cBody i k := by
  rw [inst2_addBody, inst2_p, inst2_q, inst2_c]
  exact total_step (eq_add_of_le (Order.le_of_lt_succ h))

/-! ## The convolution -/

/-- `∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i)`. -/
abbrev conv (k : PTm m) : PTm m := ap2 (sumF cBody) (succ k) k

/-- `(k + 1) · S_{k+1} = 4 (k + 1) · S_k`. -/
theorem conv_step (k : PTm m) :
    Γ ⊢[PRAAx] succ k * conv (succ k) ≐ num 4 * succ k * conv k := by
  have shiftS : Syn.shift (succ k) = succ (Syn.shift k) := by simp [Syn.shift]
  have shiftSS : Syn.shift (succ (succ k)) = succ (succ (Syn.shift k)) := by simp [Syn.shift]
  have shiftK : Syn.shift (num 4 * succ k) = num 4 * succ (Syn.shift k) := by simp [Syn.shift]
  have scale : Γ ⊢[PRAAx] ap2 (sumF (addBody uBody vBody)) (succ (succ k)) (succ k) ≐
      succ k * conv (succ k) :=
    sum_scale_bounded _ cBody _ _ _ _ (.allI (.impI (by
      rw [shiftSS, shiftS]
      exact weight_split Prf.hyp0)))
  have split := sum_add (Γ := Γ) uBody vBody (succ (succ k)) (succ k)
  have a1 := sum_shift (Γ := Γ) uBody (succ k) (succ k)
  have a0 : Γ ⊢[PRAAx] inst2 uBody zero (succ k) ≐ zero := by
    rw [inst2_u]
    exact zero_mul _
  have a2 : Γ ⊢[PRAAx] ap2 (sumF (shiftBody uBody)) (succ k) (succ k) ≐
      ap2 (sumF pBody) (succ k) k :=
    sum_congr_bounded _ _ _ _ _ (.allI (.impI (by
      rw [shiftS]
      exact first_point _ _)))
  have b1 := sum_succ' (Γ := Γ) vBody (succ k) (succ k)
  have b0 : Γ ⊢[PRAAx] inst2 vBody (succ k) (succ k) ≐ zero := by
    rw [inst2_v]
    exact (congrMul (monus_self _) (.eqRefl _)).eqTrans (zero_mul _)
  have b2 : Γ ⊢[PRAAx] ap2 (sumF vBody) (succ k) (succ k) ≐ ap2 (sumF qBody) (succ k) k :=
    sum_congr_bounded _ _ _ _ _ (.allI (.impI (by
      rw [shiftS]
      exact second_point Prf.hyp0)))
  have s1 := sum_add (Γ := Γ) pBody qBody (succ k) k
  have s2 : Γ ⊢[PRAAx] ap2 (sumF (addBody pBody qBody)) (succ k) k ≐ num 4 * succ k * conv k :=
    sum_scale_bounded _ cBody _ _ _ _ (.allI (.impI (by
      rw [shiftK, shiftS]
      exact total_point Prf.hyp0)))
  refine withEq scale fun f₁ => withEq split fun f₂ => withEq a1 fun f₃ => withEq a0 fun f₄ =>
    withEq a2 fun f₅ => withEq b1 fun f₆ => withEq b0 fun f₇ => withEq b2 fun f₈ =>
    withEq s1 fun f₉ => withEq s2 fun f₁₀ => ?_
  ipra_lc -f₁ + f₂ + f₃ + f₄ + f₅ + f₆ + f₇ + f₈ - f₉ + f₁₀

/-- `∑_{i ≤ k} C(2i, i) · C(2(k − i), k − i) = 4^k`; variable `0 = k`. -/
abbrev convFormula : Fm PTm 1 := conv (var 0) ≐ pw (num 4) (var 0)

theorem conv_open : ([] : List (Fm PTm 1)) ⊢[PRAAx] convFormula := by
  ipra_ind [subst_ap2]
  · refine (sum_singleton cBody zero).eqTrans ?_
    rw [inst2_c]
    have c₀ := binom_zero' (Γ := ([] : List (Fm PTm 0))) (two * zero)
    exact ((congrMul c₀ ((central_congr (monus_self zero)).eqTrans c₀)).eqTrans (one_mul _)).eqTrans
      (pw_zero _).eqSymm
  · have st := conv_step (Γ := [convFormula]) (var 0)
    refine mul_eq_cancel_at (d := succ (var 0)) (c := var 0) (.eqRefl _) ?_
    refine withEq st fun f₁ => withEq (Prf.hyp0 : [convFormula] ⊢[PRAAx] convFormula) fun f₂ =>
      withEq (pw_succ (Γ := [convFormula]) (num 4) (var 0)) fun f₃ => ?_
    ipra_lc f₁ + (4 * (Groth.ι (Q.mk [convFormula] (var 0)) + 1)) * f₂ -
      (Groth.ι (Q.mk [convFormula] (var 0)) + 1) * f₃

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
