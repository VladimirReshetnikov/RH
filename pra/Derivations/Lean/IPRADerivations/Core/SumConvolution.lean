import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.CommonLemmas

/-!
# Anti-diagonals of a triangular double sum, and the product of two truncated sums

For bodies `f(i, x)` and `g(j, x)`:

* `sum_triangle_conv`: the lower triangle regrouped by anti-diagonals,
  `∑_{i ≤ J} f(i) · ∑_{j ≤ J − i} g(j) = ∑_{k ≤ J} ∑_{i ≤ k} f(i) · g(k − i)`;
* `sum_mul_sum_triangle`: the product of two sums of the same length is the anti-diagonals up to `J`
  plus the upper triangle,
  `(∑_{i ≤ J} f(i)) · (∑_{j ≤ J} g(j)) = ∑_{k ≤ J} ∑_{i ≤ k} f(i) · g(k − i) + ∑_{i ≤ J} f(i) · ∑_{m < i} g(J + 1 − i + m)`.

These are the two identities behind multiplying truncated power series: with `f(i) = a_i x^i` and
`g(j) = b_j x^j` the `k`-th anti-diagonal is `x^k` times the convolution `∑_{i ≤ k} a_i b_{k−i}` and every
term of the upper triangle carries the factor `x^(J+1)`.

`sum_triangle_conv` is proved by induction on `J`. With `G(m) = ∑_{j ≤ m} g(j)`, row `i ≤ J` of the
triangle of height `J + 1` is `f(i) · (G(J − i) + g(J + 1 − i))`, and the new last row is
`f(J + 1) · g(0)`. So the triangle grows by exactly the anti-diagonal `J + 1`, as does the right side.
No index is reflected and no rectangle is exchanged.

Bodies; variables `0 = ` index, `1 = ` parameter:

* `triB f g (i, ⟨J, x⟩) = f(i, x) · ∑_{j ≤ J − i} g(j, x)`, a row of the triangle;
* `convB f g (i, ⟨k, x⟩) = f(i, x) · g(k − i, x)`, an entry of the anti-diagonal `k`;
* `diagB f g (k, x) = ∑_{i ≤ k} f(i, x) · g(k − i, x)`, the anti-diagonal `k`;
* `convUpperB f g (i, ⟨J, x⟩) = f(i, x) · ∑_{m < i} g(J + 1 − i + m, x)`, the part of row `i` above the
  anti-diagonal `J`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `f(i, snd z) · ∑_{j ≤ fst z ∸ i} g(j, snd z)`. -/
def triB (f g : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] f *
    ap2 (sumF g) (succ (monus (fstT (var 1)) (var 0))) (sndT (var 1))

/-- `f(i, snd w) · g(fst w ∸ i, snd w)`. -/
def convB (f g : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] f * Syn.subst ![monus (fstT (var 1)) (var 0), sndT (var 1)] g

/-- `∑_{i ≤ k} f(i, x) · g(k ∸ i, x)`. -/
def diagB (f g : PTm 2) : PTm 2 := ap2 (sumF (convB f g)) (succ (var 0)) (pairT (var 0) (var 1))

/-- `f(i, snd z) · ∑_{m < i} g(succ (fst z ∸ i) + m, snd z)`. -/
def convUpperB (f g : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] f *
    ap2 (sumF (offB g)) (var 0) (pairT (succ (monus (fstT (var 1)) (var 0))) (sndT (var 1)))

theorem inst2_triB (f g : PTm 2) (i z : PTm n) :
    inst2 (triB f g) i z =
      inst2 f i (sndT z) * ap2 (sumF g) (succ (monus (fstT z) i)) (sndT z) := by
  simp only [inst2, triB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · congr 1; funext j; fin_cases j <;> simp
  · simp

theorem inst2_convB (f g : PTm 2) (i w : PTm n) :
    inst2 (convB f g) i w = inst2 f i (sndT w) * inst2 g (monus (fstT w) i) (sndT w) := by
  simp only [inst2, convB, PTm.subst_mul, Syn.subst_subst]
  congr 1 <;> (congr 1; funext j; fin_cases j <;> simp)

theorem inst2_diagB (f g : PTm 2) (k x : PTm n) :
    inst2 (diagB f g) k x = ap2 (sumF (convB f g)) (succ k) (pairT k x) := by simp [inst2, diagB]

theorem inst2_convUpperB (f g : PTm 2) (i z : PTm n) :
    inst2 (convUpperB f g) i z =
      inst2 f i (sndT z) * ap2 (sumF (offB g)) i (pairT (succ (monus (fstT z) i)) (sndT z)) := by
  simp only [inst2, convUpperB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · congr 1; funext j; fin_cases j <;> simp
  · simp

/-- A row of the triangle at an explicit pair. -/
theorem triB_at (f g : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (triB f g) i (pairT J x) ≐ inst2 f i x * ap2 (sumF g) (succ (monus J i)) x := by
  rw [inst2_triB]
  exact congrMul (congrInst2 f (.eqRefl _) (snd_pair _ _))
    (congrAp2 (sumF g) (congrSucc (congrMonus (fst_pair _ _) (.eqRefl _))) (snd_pair _ _))

/-- An entry of an anti-diagonal at an explicit pair. -/
theorem convB_at (f g : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (convB f g) i (pairT k x) ≐ inst2 f i x * inst2 g (monus k i) x := by
  rw [inst2_convB]
  exact congrMul (congrInst2 f (.eqRefl _) (snd_pair _ _))
    (congrInst2 g (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- The upper part of a row at an explicit pair. -/
theorem convUpperB_at (f g : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (convUpperB f g) i (pairT J x) ≐
      inst2 f i x * ap2 (sumF (offB g)) i (pairT (succ (monus J i)) x) := by
  rw [inst2_convUpperB]
  exact congrMul (congrInst2 f (.eqRefl _) (snd_pair _ _))
    (congrAp2 (sumF (offB g)) (.eqRefl _)
      (congrPairT (congrSucc (congrMonus (fst_pair _ _) (.eqRefl _))) (snd_pair _ _)))

/-! ## The lower triangle by anti-diagonals -/

/-- `∑_{i ≤ J} f(i, x) · ∑_{j ≤ J − i} g(j, x)`. -/
abbrev triSum (f g : PTm 2) (J x : PTm n) : PTm n := ap2 (sumF (triB f g)) (succ J) (pairT J x)

/-- `∑_{k ≤ J} ∑_{i ≤ k} f(i, x) · g(k − i, x)`. -/
abbrev diagSum (f g : PTm 2) (J x : PTm n) : PTm n := ap2 (sumF (diagB f g)) (succ J) x

/-- For `i ≤ J`, row `i` at height `J + 1` is row `i` at height `J` plus the entry `i` of the
anti-diagonal `J + 1`. -/
theorem tri_point (f g : PTm 2) {i J x : PTm n} (h : Γ ⊢[PRAAx] lt i (succ J)) :
    Γ ⊢[PRAAx] inst2 (triB f g) i (pairT (succ J) x) ≐
      inst2 (PairedSum.mixB (triB f g) (convB f g)) i (pairT (pairT J x) (pairT (succ J) x)) := by
  have e := Common.monus_succ_of_le (Order.le_of_lt_succ h)
  have s := (congrAp2 (sumF g) (congrSucc e) (.eqRefl x)).eqTrans (sum_succ' g (succ (monus J i)) x)
  have t := congrInst2 g e.eqSymm (.eqRefl x)
  refine (triB_at f g i (succ J) x).eqTrans (.eqTrans ?_ (PairedSum.mix_at _ _ i _ _).eqSymm)
  refine .eqTrans ?_ (congrAdd (triB_at f g i J x) (convB_at f g i (succ J) x)).eqSymm
  exact (congrMul (.eqRefl _) (s.eqTrans (congrAdd (.eqRefl _) t))).eqTrans (mul_add _ _ _)

/-- The last row of the triangle of height `J` is the last entry of the anti-diagonal `J`. -/
theorem tri_last (f g : PTm 2) (J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (triB f g) J (pairT J x) ≐ inst2 (convB f g) J (pairT J x) := by
  have z := monus_self (Γ := Γ) J
  refine (triB_at f g J J x).eqTrans (.eqTrans (congrMul (.eqRefl _) ?_) (convB_at f g J J x).eqSymm)
  exact (congrAp2 (sumF g) (congrSucc z) (.eqRefl x)).eqTrans
    ((sum_singleton g x).eqTrans (congrInst2 g z.eqSymm (.eqRefl x)))

theorem tri_step (f g : PTm 2) {J x : PTm n}
    (ih : Γ ⊢[PRAAx] triSum f g J x ≐ diagSum f g J x) :
    Γ ⊢[PRAAx] triSum f g (succ J) x ≐ diagSum f g (succ J) x := by
  have l1 := sum_succ' (Γ := Γ) (triB f g) (succ J) (pairT (succ J) x)
  have l2 : Γ ⊢[PRAAx] ap2 (sumF (triB f g)) (succ J) (pairT (succ J) x) ≐
      triSum f g J x + ap2 (sumF (convB f g)) (succ J) (pairT (succ J) x) := by
    refine (sum_congr_bounded (triB f g) (PairedSum.mixB (triB f g) (convB f g))
      (pairT (succ J) x) (pairT (pairT J x) (pairT (succ J) x)) (succ J) (.allI (.impI ?_))).eqTrans
      (PairedSum.sum_mix (triB f g) (convB f g) (succ J) (pairT J x) (pairT (succ J) x))
    simp only [shift_pairT, shift_succ'']
    exact tri_point f g Prf.hyp0
  have l3 := tri_last (Γ := Γ) f g (succ J) x
  have r1 := sum_succ' (Γ := Γ) (diagB f g) (succ J) x
  rw [inst2_diagB] at r1
  have r2 := sum_succ' (Γ := Γ) (convB f g) (succ J) (pairT (succ J) x)
  refine withEq l1 fun e₁ => withEq l2 fun e₂ => withEq l3 fun e₃ => withEq r1 fun e₄ =>
    withEq r2 fun e₅ => withEq ih fun e₆ => ?_
  ipra_lc e₁ + e₂ + e₃ - e₄ - e₅ + e₆

/-- Variables: `0 = J`, `1 = x`. -/
private abbrev triF (f g : PTm 2) : Fm PTm 2 :=
  triSum f g (var 0) (var 1) ≐ diagSum f g (var 0) (var 1)

private theorem tri₀ (f g : PTm 2) : ([] : List (Fm PTm 2)) ⊢[PRAAx] triF f g := by
  ipra_ind [subst_ap2, subst_pairT]
  · refine (sum_singleton (triB f g) _).eqTrans (.eqTrans ?_ (sum_singleton (diagB f g) _).eqSymm)
    rw [inst2_diagB]
    exact (tri_last f g zero _).eqTrans (sum_singleton (convB f g) _).eqSymm
  · exact tri_step f g Prf.hyp0

/-- **The lower triangle regrouped by anti-diagonals.**
`∑_{i ≤ J} f(i, x) · ∑_{j ≤ J − i} g(j, x) = ∑_{k ≤ J} ∑_{i ≤ k} f(i, x) · g(k − i, x)`. -/
theorem sum_triangle_conv (f g : PTm 2) (J x : PTm n) :
    Γ ⊢[PRAAx] triSum f g J x ≐ diagSum f g J x := by
  have h := inst (Γ := Γ) (tri₀ f g) (![J, x] : Fin 2 → PTm n)
  simpa using h

/-! ## The product of two truncated sums -/

/-- For `i ≤ J`, row `i` of the full product is its part in the triangle plus its upper part. -/
theorem row_split (f g : PTm 2) {i J x : PTm n} (h : Γ ⊢[PRAAx] lt i (succ J)) :
    Γ ⊢[PRAAx] inst2 f i x * ap2 (sumF g) (succ J) x ≐
      inst2 (addBody (triB f g) (convUpperB f g)) i (pairT J x) := by
  have e := eq_add_of_le (Order.le_of_lt_succ h)
  have len : Γ ⊢[PRAAx] succ J ≐ succ (monus J i) + i := by
    refine withEq e fun f₁ => ?_
    ipra_lc f₁
  have s := (congrAp2 (sumF g) len (.eqRefl x)).eqTrans (sum_split g (succ (monus J i)) i x)
  rw [inst2_addBody]
  refine .eqTrans ?_ (congrAdd (triB_at f g i J x) (convUpperB_at f g i J x)).eqSymm
  exact (congrMul (.eqRefl _) s).eqTrans (mul_add _ _ _)

/-- **The product of two truncated sums.**
`(∑_{i ≤ J} f(i, x)) · (∑_{j ≤ J} g(j, x))` is the sum of the anti-diagonals `k ≤ J` plus the upper
triangle `∑_{i ≤ J} f(i, x) · ∑_{m < i} g(J + 1 − i + m, x)`. -/
theorem sum_mul_sum_triangle (f g : PTm 2) (J x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ J) x * ap2 (sumF g) (succ J) x ≐
      diagSum f g J x + ap2 (sumF (convUpperB f g)) (succ J) (pairT J x) := by
  have hQ : Syn.shift (ap2 (sumF g) (succ J) x) = ap2 (sumF g) (succ (Syn.shift J)) (Syn.shift x) := by
    simp only [Syn.shift, subst_ap2, ConciseIPRA.PTm.subst_succ]
  have a : Γ ⊢[PRAAx] ap2 (sumF (addBody (triB f g) (convUpperB f g))) (succ J) (pairT J x) ≐
      ap2 (sumF g) (succ J) x * ap2 (sumF f) (succ J) x :=
    sum_scale_bounded (addBody (triB f g) (convUpperB f g)) f (succ J) (ap2 (sumF g) (succ J) x) x (pairT J x)
      (.allI (.impI (by
        simp only [shift_pairT, shift_succ'', hQ]
        exact (row_split f g Prf.hyp0).eqSymm.eqTrans (mul_comm _ _))))
  have b := sum_add (Γ := Γ) (triB f g) (convUpperB f g) (succ J) (pairT J x)
  have c := sum_triangle_conv (Γ := Γ) f g J x
  refine withEq a fun e₁ => withEq b fun e₂ => withEq c fun e₃ => ?_
  ipra_lc -e₁ + e₂ + e₃

#print axioms sum_triangle_conv
#print axioms sum_mul_sum_triangle

end LeanProofs.IPRA
