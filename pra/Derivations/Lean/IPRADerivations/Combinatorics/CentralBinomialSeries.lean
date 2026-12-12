import IPRADerivations.Combinatorics.CentralBinomialConvolution
import IPRADerivations.Core.SumConvolution
import IPRADerivations.Core.Powers

/-!
# The truncated series of `(1 − 4x)^(-1/2)`

Write `B_J(x) = ∑_{j ≤ J} C(2j, j) x^j`. Then

* `series_square`: `B_J(x)² = ∑_{k ≤ J} (4x)^k + x^(J+1) · R_J(x)`, with the explicit remainder
  `R_J(x) = ∑_{i ≤ J} C(2i, i) · ∑_{m < i} C(2(J + 1 − i + m), J + 1 − i + m) · x^m`;
* `inverse_sqrt_truncation`: the same statement multiplied by `1 − 4x` and written without subtraction,
  `B_J(x)² + (4x)^(J+1) + 4x · x^(J+1) R_J(x) = 1 + 4x · B_J(x)² + x^(J+1) R_J(x)`,
  that is `(1 − 4x) · B_J(x)² = 1 − (4x)^(J+1) + (1 − 4x) · x^(J+1) R_J(x)`.

So `(1 − 4x) · B_J(x)²` agrees with `1` up to a multiple of `x^(J+1)`. Substituting `x = −D/4` gives the
truncation of `S = (1 + D)^(-1/2) = ∑ (−1)^j C(2j, j) 4^(-j) D^j` with `(1 + D) · S_J² ≡ 1` modulo
`D^(J+1)`: the square-root correction of an approximate isometry of lattices in the determinant
chapter of the proof plan. The identities here are for natural numbers `x`; signs and matrices are
not treated.

The proof multiplies the two truncated sums with `sum_mul_sum_triangle`. The anti-diagonal `k` is
`x^k · ∑_{i ≤ k} C(2i, i) C(2(k − i), k − i) = x^k · 4^k` by the convolution of central binomial
coefficients, and every term of the upper triangle carries `x^i · x^(J+1−i) = x^(J+1)`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Combinatorics.CentralBinomialSeries

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial
open LeanProofs.IPRA.Combinatorics.CentralBinomialConvolution (central central_congr cBody inst2_c conv conv_eq)

variable {m : ℕ} {Γ : List (Fm PTm m)}

theorem pw_congr {a a' b b' : PTm m} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pw a b ≐ pw a' b' := congrAp2 powF h₂ h₁

/-! ## Three ring steps over arbitrary terms -/

private theorem diag_ring {a b X Y Z : PTm m} (p : Γ ⊢[PRAAx] Z ≐ X * Y) :
    Γ ⊢[PRAAx] a * X * (b * Y) ≐ Z * (a * b) := by
  refine withEq p fun f => ?_
  ipra_lc -(Groth.ι (Q.mk Γ a) * Groth.ι (Q.mk Γ b)) * f

private theorem scale_out {c X Y Z : PTm m} (p : Γ ⊢[PRAAx] Z ≐ X * Y) :
    Γ ⊢[PRAAx] c * Z ≐ X * (c * Y) := by
  refine withEq p fun f => ?_
  ipra_lc Groth.ι (Q.mk Γ c) * f

private theorem regroup {c X Y Z T : PTm m} (p : Γ ⊢[PRAAx] Z ≐ X * Y) :
    Γ ⊢[PRAAx] c * X * (Y * T) ≐ Z * (c * T) := by
  refine withEq p fun f => ?_
  ipra_lc -(Groth.ι (Q.mk Γ c) * Groth.ι (Q.mk Γ T)) * f

/-! ## The summands -/

/-- `C(2i, i) · x^i`; variables `0 = i`, `1 = x`. -/
abbrev sB : PTm 2 := central (var 0) * pw (var 1) (var 0)
/-- `(4x)^k`; variables `0 = k`, `1 = x`. -/
abbrev gB : PTm 2 := pw (num 4 * var 1) (var 0)
/-- `C(2(M + j), M + j) · x^j`; variables `0 = j`, `1 = ⟨M, x⟩`. -/
abbrev tB : PTm 2 := central (fstT (var 1) + var 0) * pw (sndT (var 1)) (var 0)
/-- `C(2i, i) · ∑_{j < i} C(2(J + 1 − i + j), J + 1 − i + j) · x^j`; variables `0 = i`, `1 = ⟨J, x⟩`. -/
abbrev rB : PTm 2 :=
  central (var 0) * ap2 (sumF tB) (var 0) (pairT (succ (monus (fstT (var 1)) (var 0))) (sndT (var 1)))

theorem inst2_s (i x : PTm m) : inst2 sB i x = central i * pw x i := by simp [inst2]
theorem inst2_g (k x : PTm m) : inst2 gB k x = pw (num 4 * x) k := by simp [inst2]
theorem inst2_t (j z : PTm m) : inst2 tB j z = central (fstT z + j) * pw (sndT z) j := by
  simp [inst2]
theorem inst2_r (i z : PTm m) :
    inst2 rB i z = central i * ap2 (sumF tB) i (pairT (succ (monus (fstT z) i)) (sndT z)) := by
  simp [inst2]

theorem t_at (j M x : PTm m) :
    Γ ⊢[PRAAx] inst2 tB j (pairT M x) ≐ central (M + j) * pw x j := by
  rw [inst2_t]
  exact congrMul (central_congr (congrAdd (fst_pair _ _) (.eqRefl _)))
    (pw_congr (snd_pair _ _) (.eqRefl _))

theorem r_at (i J x : PTm m) :
    Γ ⊢[PRAAx] inst2 rB i (pairT J x) ≐
      central i * ap2 (sumF tB) i (pairT (succ (monus J i)) x) := by
  rw [inst2_r]
  exact congrMul (.eqRefl _) (congrAp2 (sumF tB) (.eqRefl _)
    (congrPairT (congrSucc (congrMonus (fst_pair _ _) (.eqRefl _))) (snd_pair _ _)))

/-- `∑_{j ≤ J} C(2j, j) x^j`. -/
abbrev series (J x : PTm m) : PTm m := ap2 (sumF sB) (succ J) x
/-- `∑_{k ≤ J} (4x)^k`. -/
abbrev geom (J x : PTm m) : PTm m := ap2 (sumF gB) (succ J) x
/-- The remainder `R_J(x)`. -/
abbrev upper (J x : PTm m) : PTm m := ap2 (sumF rB) (succ J) (pairT J x)

/-! ## The anti-diagonals -/

/-- For `i ≤ k`, the entry `i` of the anti-diagonal `k` is `x^k` times the summand of the
convolution. -/
theorem diag_point {i k x : PTm m} (h : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] inst2 (convB sB sB) i (pairT k x) ≐ pw x k * inst2 cBody i k := by
  have e := eq_add_of_le (Order.le_of_lt_succ h)
  have p := (pw_congr (.eqRefl x) e).eqTrans (pw_add x i (monus k i))
  refine (convB_at sB sB i k x).eqTrans ?_
  rw [inst2_s, inst2_s, inst2_c]
  exact diag_ring p

/-- The anti-diagonal `k` of the square is `(4x)^k`. -/
theorem diag_value (k x : PTm m) : Γ ⊢[PRAAx] inst2 (diagB sB sB) k x ≐ inst2 gB k x := by
  have hp : Syn.shift (pw x k) = pw (Syn.shift x) (Syn.shift k) := by simp [Syn.shift]
  have s : Γ ⊢[PRAAx] ap2 (sumF (convB sB sB)) (succ k) (pairT k x) ≐ pw x k * conv k :=
    sum_scale_bounded (convB sB sB) cBody (succ k) (pw x k) k (pairT k x) (.allI (.impI (by
      simp only [shift_pairT, shift_succ'', hp]
      exact diag_point Prf.hyp0)))
  rw [inst2_diagB, inst2_g]
  exact s.eqTrans ((congrMul (.eqRefl _) (conv_eq k)).eqTrans
    ((mul_comm _ _).eqTrans (pw_mul_bases (num 4) x k).eqSymm))

/-! ## The upper triangle -/

theorem off_point (j M x : PTm m) :
    Γ ⊢[PRAAx] inst2 (offB sB) j (pairT M x) ≐ pw x M * inst2 tB j (pairT M x) := by
  refine (inst2_offB_pair sB j M x).eqTrans ?_
  rw [inst2_s]
  exact (scale_out (pw_add x M j)).eqTrans (congrMul (.eqRefl _) (t_at j M x).eqSymm)

/-- `∑_{j < i} C(2(M + j), M + j) x^(M + j) = x^M · ∑_{j < i} C(2(M + j), M + j) x^j`. -/
theorem inner_sum (i M x : PTm m) :
    Γ ⊢[PRAAx] ap2 (sumF (offB sB)) i (pairT M x) ≐ pw x M * ap2 (sumF tB) i (pairT M x) := by
  have hp : Syn.shift (pw x M) = pw (Syn.shift x) (Syn.shift M) := by simp [Syn.shift]
  refine sum_scale_bounded (offB sB) tB i (pw x M) (pairT M x) (pairT M x) (.allI (.impI ?_))
  simp only [shift_pairT, hp]
  exact off_point _ _ _

/-- For `i ≤ J`, the upper part of row `i` is `x^(J+1)` times the summand of the remainder. -/
theorem up_point {i J x : PTm m} (h : Γ ⊢[PRAAx] lt i (succ J)) :
    Γ ⊢[PRAAx] inst2 (convUpperB sB sB) i (pairT J x) ≐ pw x (succ J) * inst2 rB i (pairT J x) := by
  have e := eq_add_of_le (Order.le_of_lt_succ h)
  have len : Γ ⊢[PRAAx] succ J ≐ i + succ (monus J i) := by
    refine withEq e fun f₁ => ?_
    ipra_lc f₁
  have p := (pw_congr (.eqRefl x) len).eqTrans (pw_add x i (succ (monus J i)))
  refine (convUpperB_at sB sB i J x).eqTrans ?_
  rw [inst2_s]
  refine (congrMul (.eqRefl _) (inner_sum i (succ (monus J i)) x)).eqTrans ?_
  exact (regroup p).eqTrans (congrMul (.eqRefl _) (r_at i J x).eqSymm)

theorem upper_sum (J x : PTm m) :
    Γ ⊢[PRAAx] ap2 (sumF (convUpperB sB sB)) (succ J) (pairT J x) ≐ pw x (succ J) * upper J x := by
  have hp : Syn.shift (pw x (succ J)) = pw (Syn.shift x) (succ (Syn.shift J)) := by simp [Syn.shift]
  refine sum_scale_bounded (convUpperB sB sB) rB (succ J) (pw x (succ J)) (pairT J x) (pairT J x)
    (.allI (.impI ?_))
  simp only [shift_pairT, shift_succ'', hp]
  exact up_point Prf.hyp0

/-! ## The square of the truncated series -/

/-- **`B_J(x)² = ∑_{k ≤ J} (4x)^k + x^(J+1) · R_J(x)`.** -/
theorem series_square (J x : PTm m) :
    Γ ⊢[PRAAx] series J x * series J x ≐ geom J x + pw x (succ J) * upper J x := by
  have d : Γ ⊢[PRAAx] diagSum sB sB J x ≐ geom J x :=
    sum_congr_bounded (diagB sB sB) gB x x (succ J) (.allI (.impI (diag_value _ _)))
  exact (sum_mul_sum_triangle sB sB J x).eqTrans (congrAdd d (upper_sum J x))

/-- `∑_{k ≤ J} (4x)^k + (4x)^(J+1) = 1 + 4x · ∑_{k ≤ J} (4x)^k`. -/
theorem geom_step (J x : PTm m) :
    Γ ⊢[PRAAx] geom J x + pw (num 4 * x) (succ J) ≐ one + num 4 * x * geom J x := by
  have hs : Syn.shift (num 4 * x) = num 4 * Syn.shift x := by simp [Syn.shift]
  have a := sum_succ' (Γ := Γ) gB (succ J) x
  have b := sum_shift (Γ := Γ) gB (succ J) x
  rw [inst2_g] at a b
  have c : Γ ⊢[PRAAx] ap2 (sumF (shiftBody gB)) (succ J) x ≐ num 4 * x * geom J x :=
    sum_scale_bounded (shiftBody gB) gB (succ J) (num 4 * x) x x (.allI (.impI (by
      rw [hs, inst2_shiftBody, inst2_g, inst2_g]
      exact (pw_succ _ _).eqTrans (mul_comm _ _))))
  refine withEq a fun e₁ => withEq b fun e₂ => withEq c fun e₃ =>
    withEq (pw_zero (Γ := Γ) (num 4 * x)) fun e₄ => ?_
  ipra_lc -e₁ + e₂ + e₃ + e₄

/-- **The truncation of `(1 − 4x) · B(x)² = 1`**, written without subtraction:
`(1 − 4x) · B_J(x)² = 1 − (4x)^(J+1) + (1 − 4x) · x^(J+1) R_J(x)`. -/
theorem inverse_sqrt_truncation (J x : PTm m) :
    Γ ⊢[PRAAx] series J x * series J x + pw (num 4 * x) (succ J) +
        num 4 * x * (pw x (succ J) * upper J x) ≐
      one + num 4 * x * (series J x * series J x) + pw x (succ J) * upper J x := by
  refine withEq (series_square (Γ := Γ) J x) fun f₁ => withEq (geom_step (Γ := Γ) J x) fun f₂ => ?_
  ipra_lc f₁ - (4 * Groth.ι (Q.mk Γ x)) * f₁ + f₂

/-- Variables: `0 = J`, `1 = x`. -/
abbrev squareFormula : Fm PTm 2 :=
  series (var 0) (var 1) * series (var 0) (var 1) ≐
    geom (var 0) (var 1) + pw (var 1) (succ (var 0)) * upper (var 0) (var 1)

/-- The square of the truncated series, as a closed derivation. -/
theorem series_square_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 squareFormula :=
  closeUniv 2 (series_square (var 0) (var 1))

#print axioms series_square_closed
#print axioms inverse_sqrt_truncation

end LeanProofs.IPRA.Combinatorics.CentralBinomialSeries
