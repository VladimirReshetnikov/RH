import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.CommonLemmas

/-!
# Bounded products

Product counterparts of the sum tools of `Core/SumLemmas`, for `∏_{i<N} f(i, x)`:

* `prod_congr_bounded`: products agree when the bodies agree below the bound (the parameters may
  differ);
* `prod_split_at`, `prod_split_of_eq` and `prod_split_of_le` split a product at a cut point.
  The prefix divides the product by `dvd_prod_prefix`.
* `prod_le_bounded`: multiply pointwise inequalities below the bound;
* `prod_le_pow_of_bounded`: bounding every factor by `B` bounds the product by `B^N`;
* `prod_factor_at`: split off any factor below the bound;
* `dvd_prod_at`, `prod_eq_term_mul_quo`: every such factor divides the product, even a zero factor;
* `prod_one`: `∏_{i<N} 1 = 1`;
* `prod_const_of`: if `h(i, y) = C` for `i < N`, then `∏_{i<N} h(i, y) = C^N`;
* `prod_pow_le_bound`: multiply pointwise bounds whose powers have a common base;
* `prod_pos_bounded`: a product of positive factors is positive;
* `prod_one_le_bounded`: a product of factors at least one is at least one;
* `prod_zero_of`: a zero factor below the bound makes the product zero;
* `pos_of_eq_succ`, `pos_mul'`: positivity helpers (`a > 0` is written `a = succ (pred a)`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Positivity helpers -/

theorem pos_of_eq_succ {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ c) : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  h.eqTrans (congrSucc ((congrPred h).eqTrans (pred_succ c)).eqSymm)

theorem pos_mul' {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  pos_of_eq_succ (c := pred a * pred b + pred a + pred b)
    ((congrMul ha hb).eqTrans (by ipra_ring))

/-! ## Congruence -/

/-- Multiplying pointwise inequalities below the bound allows independent parameters. -/
theorem prod_le_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y) := by
  ipra_qfind_upto N with
    (le (ap2 (prodF f) (var 0) (Syn.shift x)) (ap2 (prodF g) (var 0) (Syn.shift y)))
    (le_QF _ _)
  · exact le_congr (prod_zero f x).eqSymm (prod_zero g y).eqSymm (le_refl _)
  · exact le_congr (prod_succ f _ _).eqSymm (prod_succ g _ _).eqSymm
      (Common.mul_le_mul Prf.hyp1 h.atBoundedStep)

/-- Products agree when the bodies agree below the bound (with possibly different parameters). -/
theorem prod_congr_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ ap2 (prodF g) N y := by
  refine le_antisymm (prod_le_bounded f g x y N (.allImpI ?_))
    (prod_le_bounded g f y x N (.allImpI ?_))
  · exact le_congr (.eqRefl _) h.allImpOpen (le_refl _)
  · exact le_congr h.allImpOpen (.eqRefl _) (le_refl _)

/-! ## Splitting a product -/

theorem prod_split_base (f : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + zero) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) zero (pairT M x) :=
  (congrAp2 (prodF f) (add_zero M) (.eqRefl x)).eqTrans
    ((congrMul (.eqRefl _) (prod_zero (offB f) _)).eqTrans (Common.mul_one_right _)).eqSymm

theorem prod_split_step (f : PTm 2) {M K x : PTm n}
    (ih : Γ ⊢[PRAAx] ap2 (prodF f) (M + K) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x)) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + succ K) x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) (succ K) (pairT M x) := by
  have tail := (prod_succ (Γ := Γ) (offB f) K (pairT M x)).eqTrans
    (congrMul (.eqRefl _) (inst2_offB_pair f K M x))
  exact (congrAp2 (prodF f) (add_succ M K) (.eqRefl x)).eqTrans
    ((prod_succ f (M + K) x).eqTrans ((congrMul ih (.eqRefl _)).eqTrans
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) tail.eqSymm))))

/-- Variables: `0 = K` (induction), `1 = M`, `2 = x`. -/
private abbrev prodSplitF (f : PTm 2) : Fm PTm 3 :=
  ap2 (prodF f) (var 1 + var 0) (var 2) ≐
    ap2 (prodF f) (var 1) (var 2) * ap2 (prodF (offB f)) (var 0) (pairT (var 1) (var 2))

private theorem prod_split₀ (f : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] prodSplitF f := by
  ipra_ind [subst_ap2, subst_pairT]
  · exact prod_split_base f _ _
  · exact prod_split_step f Prf.hyp0

/-- `∏_{i<M+K} f(i, x) = ∏_{i<M} f(i, x) · ∏_{i<K} f(M + i, x)`. -/
theorem prod_split_at (f : PTm 2) (M K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF f) (M + K) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x) := by
  have h := inst (Γ := Γ) (prod_split₀ f) (![K, M, x] : Fin 3 → PTm n)
  simpa using h

/-! ## Constant products -/

/-- If `h(i, y) = C` for `i < N`, then `∏_{i<N} h(i, y) = C^N`. -/
theorem prod_const_of (h : PTm 2) (N C y : PTm n)
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift y) ≐ Syn.shift C))) :
    Γ ⊢[PRAAx] ap2 (prodF h) N y ≐ pw C N :=
  prod_congr_bounded h (var 1) y C N (by simpa [inst2] using hp)

/-- `∏_{i<N} 1 = 1`. -/
theorem prod_one (N x : PTm n) : Γ ⊢[PRAAx] ap2 (prodF (one : PTm 2)) N x ≐ one := by
  refine (prod_const_of one N one x ?_).eqTrans (pw_base_one _)
  simp [inst2, Syn.shift]
  exact .allImpI (.eqRefl _)

/-- Multiply pointwise bounds, adding the error exponents of the common base `C`. -/
theorem prod_pow_le_bound (f g e : PTm 2) (x y w C M N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (pw (inst2 f (var 0) (Syn.shift x)) (Syn.shift M))
        (pw (inst2 g (var 0) (Syn.shift y)) (Syn.shift M) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] le (pw (ap2 (prodF f) N x) M) (pw (ap2 (prodF g) N y) M * pw C (ap2 (sumF e) N w)) := by
  let P : Fm PTm (n + 1) :=
    le (pw (ap2 (prodF f) (var 0) (Syn.shift x)) (Syn.shift M))
      (pw (ap2 (prodF g) (var 0) (Syn.shift y)) (Syn.shift M) *
        pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)))
  ipra_qfind_upto N with P (le_QF _ _) only [P, pw, subst_le, PTm.subst_mul, subst_ap2]
  · have f0 := (congrAp2 powF (.eqRefl M) (prod_zero (Γ := Γ) f x)).eqTrans (pw_base_one M)
    have g0 := (congrAp2 powF (.eqRefl M) (prod_zero (Γ := Γ) g y)).eqTrans (pw_base_one M)
    have power := (congrAp2 powF (sum_zero (Γ := Γ) e w) (.eqRefl C)).eqTrans (pw_zero C)
    exact le_congr f0.eqSymm ((congrMul g0 power).eqTrans (one_mul _)).eqSymm (le_refl _)
  · let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have atSucc (body : PTm 2) (parameter : PTm (n + 1)) :
        Δ ⊢[PRAAx] pw (ap2 (prodF body) (succ (var 0)) parameter) (Syn.shift M) ≐
          pw (ap2 (prodF body) (var 0) parameter) (Syn.shift M) *
            pw (inst2 body (var 0) parameter) (Syn.shift M) :=
      (congrAp2 powF (.eqRefl _) (prod_succ body (var 0) parameter)).eqTrans (pw_mul_bases _ _ _)
    have estep := (congrAp2 powF (sum_succ' (Γ := Δ) e (var 0) (Syn.shift w))
      (.eqRefl (Syn.shift C))).eqTrans (pw_add _ _ _)
    refine le_congr (atSucc f (Syn.shift x)).eqSymm ?_
      (Common.mul_le_mul (Prf.hyp1 (φ := P)) h.atBoundedStep)
    refine .eqTrans ?_ (congrMul (atSucc g (Syn.shift y)).eqSymm estep.eqSymm)
    ipra_ring

/-- A bounded product with each factor at most `B` is at most `B^N`. -/
theorem prod_le_pow_of_bounded (f : PTm 2) (x N B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (pw B N) :=
  prod_le_bounded f (var 1) x B N (by simpa [inst2] using h)

/-! ## Positivity -/

/-- A product of factors at least one is at least one. -/
theorem prod_one_le_bounded (f : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le one (ap2 (prodF f) N x) := by
  refine le_congr (prod_one N x) (.eqRefl _) (prod_le_bounded one f x x N ?_)
  simpa [inst2] using h

/-- A product of positive factors is positive. -/
theorem prod_pos_bounded (f : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ succ (pred (inst2 f (var 0) (Syn.shift x)))))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ succ (pred (ap2 (prodF f) N x)) := by
  refine Common.pos_of_one_le (prod_one_le_bounded f x N (.allImpI ?_))
  exact Common.one_le_of_pos h.allImpOpen

/-! ## A factor of a bounded product -/

/-- Split a bounded product along `N ≐ M + K`. -/
theorem prod_split_of_eq (f : PTm 2) {N M K x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ M + K) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x) :=
  (congrAp2 (prodF f) hN (.eqRefl x)).eqTrans (prod_split_at f M K x)

/-- Split a bounded product along `le M N`. -/
theorem prod_split_of_le (f : PTm 2) {N M x : PTm n} (hMN : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) (monus N M) (pairT M x) :=
  prod_split_of_eq f (eq_add_of_le hMN)

/-- A prefix divides the entire product even if one of its factors vanishes. -/
theorem dvd_prod_prefix (f : PTm 2) (x : PTm n) {M N : PTm n} (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] dvd (ap2 (prodF f) M x) (ap2 (prodF f) N x) :=
  dvd_of_multiple (prod_split_of_le f h)

/-- Separate the factor at index `i` by splitting immediately after it. -/
theorem prod_factor_at (f : PTm 2) {N i x : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ inst2 f i x *
      (ap2 (prodF f) i x * ap2 (prodF (offB f)) (monus N (succ i)) (pairT (succ i) x)) := by
  refine (prod_split_of_le f (M := succ i) hi).eqTrans ?_
  exact (congrMul ((prod_succ f i x).eqTrans (mul_comm _ _)) (.eqRefl _)).eqTrans (mul_assoc _ _ _)

/-- A zero factor below the bound makes the product zero. -/
theorem prod_zero_of (f : PTm 2) {N i x : PTm n} (hi : Γ ⊢[PRAAx] lt i N)
    (hf : Γ ⊢[PRAAx] inst2 f i x ≐ zero) : Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ zero :=
  (prod_factor_at f (x := x) hi).eqTrans (mul_eq_zero_of_left hf)

theorem zero_step (f : PTm 2) {N i x : PTm n}
    (_ih : Γ ⊢[PRAAx] lt i N ⟶ ((inst2 f i x ≐ zero) ⟶ (ap2 (prodF f) N x ≐ zero))) :
    Γ ⊢[PRAAx] lt i (succ N) ⟶ ((inst2 f i x ≐ zero) ⟶ (ap2 (prodF f) (succ N) x ≐ zero)) :=
  .impI (.impI (prod_zero_of f (x := x) Prf.hyp1 Prf.hyp0))

/-- Every factor divides the product, with no positivity hypothesis. -/
theorem dvd_prod_at (f : PTm 2) {N i x : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dvd (inst2 f i x) (ap2 (prodF f) N x) :=
  dvd_of_multiple (prod_factor_at f (x := x) hi)

/-- Division by the chosen factor gives an exact multiplier, even if the factor is zero. -/
theorem prod_eq_term_mul_quo (f : PTm 2) {N i x : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ inst2 f i x * quo (ap2 (prodF f) N x) (inst2 f i x) :=
  factor_of_dvd (dvd_prod_at f (x := x) hi)

end LeanProofs.IPRA
