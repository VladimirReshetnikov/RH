import IPRADerivations.Core.Pairing
import IPRADerivations.Core.LinearCombination

/-!
# Division with remainder in iPRA

For a divisor `K`, the remainder and the quotient are defined by recursion on the
dividend:
`rem 0 K = 0`, `rem (z + 1) K = (rem z K + 1) (1 ∸ eqb (rem z K + 1) K)`, and
`quo 0 K = 0`, `quo (z + 1) K = quo z K + eqb (rem z K + 1) K`.
`Division.rem_by_zero` proves `rem z 0 = z`. The reconstruction
`x = d * quo x d + rem x d` (`div_mod_eq`) therefore holds for every divisor.
`Division.rem_add_congr_all` and `Division.rem_mul_congr_all` show that addition
and multiplication preserve congruences for all moduli.

For `K ≥ 1` (written `K = S K'`):

* `div_mod`: `z = K quo z + rem z` and `rem z < K`, by induction on `z`;
* `euclid_unique`: `Kq + r = Kq' + r'` with `r, r' < K` gives `q = q'` and `r = r'`;
* `div_mod_unique`: `z = Kq + r` with `r < K` gives `quo z = q` and `rem z = r`;
* `Division.mul_quo_le` and `Division.lt_mul_succ_quo` bound the dividend by consecutive multiples.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm Atoms
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The remainder step; variables `0 = z`, `1 = rem z K`, `2 = K`. -/
abbrev remStep : PTm 3 := succ (var 1) * monus one (eqb (succ (var 1)) (var 2))
abbrev remF : PR 2 := rec2 zero remStep
/-- `z mod K`. -/
abbrev rem (z K : PTm n) : PTm n := ap2 remF z K

/-- Equal dividends have equal remainders for any fixed modulus. -/
theorem rem_of_eq {x y M : PTm n} (eq : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  congrAp2 remF eq (.eqRefl M)

/-- The quotient step; variables `0 = z`, `1 = quo z K`, `2 = K`. -/
abbrev quoStep : PTm 3 := var 1 + eqb (succ (rem (var 0) (var 2))) (var 2)
abbrev quoF : PR 2 := rec2 zero quoStep
/-- `z div K`. -/
abbrev quo (z K : PTm n) : PTm n := ap2 quoF z K

theorem rem_zero (K : PTm n) : Γ ⊢[PRAAx] rem zero K ≐ zero := by
  simpa using rec2_zero (Γ := Γ) zero remStep K

theorem rem_succ (z K : PTm n) :
    Γ ⊢[PRAAx] rem (succ z) K ≐ succ (rem z K) * monus one (eqb (succ (rem z K)) K) := by
  have h := rec2_succ (Γ := Γ) zero remStep z K
  simp only [PTm.subst_mul, PTm.subst_monus, subst_eqb, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at h
  exact h

theorem quo_zero (K : PTm n) : Γ ⊢[PRAAx] quo zero K ≐ zero := by
  simpa using rec2_zero (Γ := Γ) zero quoStep K

theorem quo_succ (z K : PTm n) :
    Γ ⊢[PRAAx] quo (succ z) K ≐ quo z K + eqb (succ (rem z K)) K := by
  have h := rec2_succ (Γ := Γ) zero quoStep z K
  simp only [PTm.subst_add, subst_eqb, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at h
  exact h

namespace Division

/-- A zero carry bit leaves the quotient fixed and advances the remainder. -/
theorem div_mod_succ_no_carry {z K : PTm n} (h : Γ ⊢[PRAAx] eqb (succ (rem z K)) K ≐ zero) :
    Γ ⊢[PRAAx] (quo (succ z) K ≐ quo z K) ⋏ (rem (succ z) K ≐ succ (rem z K)) :=
  .andI ((quo_succ z K).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _)))
    ((rem_succ z K).eqTrans ((congrMul (.eqRefl _)
      ((congrMonus (.eqRefl _) h).eqTrans (monus_zero one))).eqTrans
      ((mul_comm _ _).eqTrans (one_mul _))))

/-- A unit carry bit advances the quotient and resets the remainder to zero. -/
theorem div_mod_succ_carry {z K : PTm n} (h : Γ ⊢[PRAAx] eqb (succ (rem z K)) K ≐ one) :
    Γ ⊢[PRAAx] (quo (succ z) K ≐ succ (quo z K)) ⋏ (rem (succ z) K ≐ zero) :=
  .andI ((quo_succ z K).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (succ_eq_add_one _).eqSymm))
    ((rem_succ z K).eqTrans ((congrMul (.eqRefl _)
      ((congrMonus (.eqRefl _) h).eqTrans (monus_self one))).eqTrans (mul_zero _)))

/-- The remainder modulo zero is the dividend, since the carry bit stays zero. -/
theorem rem_by_zero {k : ℕ} {Γ : List (Fm PTm k)} (z : PTm k) : Γ ⊢[PRAAx] rem z zero ≐ z := by
  ipra_qfind_at z with (rem (var 0) zero ≐ var 0)
  · exact rem_zero _
  · exact (div_mod_succ_no_carry (z := var 0) (K := zero)
      (eqb_of_ne (.impI (succ_ne_zero Prf.hyp0)))).andE₂.eqTrans (congrSucc Prf.hyp0)

end Division

/-- `0 < S K'`. -/
theorem zero_lt_succ (K' : PTm n) : Γ ⊢[PRAAx] lt zero (succ K') :=
  Order.lt_succ_of_le (zero_le K')

/-! ## Existence -/

/-- The invariant; variables `0 = z`, `1 = K'`, with `K = S K'`. -/
abbrev divModF : Fm PTm 2 :=
  (var 0 ≐ succ (var 1) * quo (var 0) (succ (var 1)) + rem (var 0) (succ (var 1))) ⋏
    lt (rem (var 0) (succ (var 1))) (succ (var 1))

private abbrev Kv : PTm 2 := succ (var 1)
private abbrev Rv : PTm 2 := rem (var 0) (succ (var 1))
private abbrev Qv : PTm 2 := quo (var 0) (succ (var 1))

private theorem div_mod₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] divModF := by
  ipra_ind (⟨trivial, lt_QF _ _⟩) [subst_lt, subst_ap2]
  · refine .andI ?_ (lt_congr (rem_zero _).eqSymm (.eqRefl _) (zero_lt_succ _))
    exact ((congrAdd (mul_eq_zero_of_right (quo_zero _)) (rem_zero _)).eqTrans (zero_add _)).eqSymm
  · have hz : [divModF] ⊢[PRAAx] var 0 ≐ Kv * Qv + Rv := .andE₁ Prf.hyp0
    have hr : [divModF] ⊢[PRAAx] lt Rv Kv := .andE₂ Prf.hyp0
    have step := (congrSucc hz).eqTrans (add_succ (Kv * Qv) Rv).eqSymm
    refine .orE (eq_or_ne (succ Rv) Kv) ?_ ?_
    · have h := Division.div_mod_succ_carry (Γ := _ :: [divModF]) (z := var 0) (K := Kv) (eqb_of_eq Prf.hyp0)
      refine .andI (step.wk.eqTrans ?_) (lt_congr h.andE₂.eqSymm (.eqRefl _) (zero_lt_succ _))
      refine (congrAdd (.eqRefl _) Prf.hyp0).eqTrans ?_
      have q := (congrMul (.eqRefl Kv) h.andE₁).eqTrans (mul_succ _ _)
      exact ((congrAdd q h.andE₂).eqTrans (add_zero _)).eqSymm
    · have h := Division.div_mod_succ_no_carry (Γ := _ :: [divModF]) (z := var 0) (K := Kv) (eqb_of_ne Prf.hyp0)
      exact .andI (step.wk.eqTrans (congrAdd (congrMul (.eqRefl _) h.andE₁.eqSymm) h.andE₂.eqSymm))
        (lt_congr h.andE₂.eqSymm (.eqRefl _) (Order.lt_of_le_of_ne hr.wk Prf.hyp0))

/-- `z = K quo z + rem z` and `rem z < K`, for `K = S K'`. -/
theorem div_mod (z K' : PTm n) :
    Γ ⊢[PRAAx] (z ≐ succ K' * quo z (succ K') + rem z (succ K')) ⋏ lt (rem z (succ K')) (succ K') := by
  have h := inst (Γ := Γ) div_mod₀ (![z, K'] : Fin 2 → PTm n)
  simpa using h

/-- `x = y quo x y + rem x y` and `rem x y < y`, for `y = S c`. -/
theorem div_mod_at {x y c : PTm n} (hy : Γ ⊢[PRAAx] y ≐ succ c) :
    Γ ⊢[PRAAx] (x ≐ y * quo x y + rem x y) ⋏ lt (rem x y) y := by
  have d := div_mod (Γ := Γ) x c
  have hq : Γ ⊢[PRAAx] quo x (succ c) ≐ quo x y := congrAp2 quoF (.eqRefl _) hy.eqSymm
  have hr : Γ ⊢[PRAAx] rem x (succ c) ≐ rem x y := congrAp2 remF (.eqRefl _) hy.eqSymm
  refine .andI ((Prf.andE₁ d).eqTrans (congrAdd (congrMul hy.eqSymm hq) hr)) ?_
  exact lt_congr hr hy.eqSymm (Prf.andE₂ d)

/-- Quotient and remainder reconstruct the dividend for every divisor, including zero. -/
theorem div_mod_eq (x d : PTm n) : Γ ⊢[PRAAx] x ≐ d * quo x d + rem x d := by
  refine .orE (zero_or_succ d) ?_ (div_mod_at (x := x) (y := d) (c := pred d) Prf.hyp0).andE₁
  exact ((congrAdd (mul_eq_zero_of_left (b := quo x d) Prf.hyp0) (congrAp2 remF (.eqRefl x) Prf.hyp0)).eqTrans
    ((zero_add _).eqTrans (Division.rem_by_zero x))).eqSymm

/-! ## Uniqueness -/

theorem euclid_unique {K q q' r r' : PTm n} (h : Γ ⊢[PRAAx] K * q + r ≐ K * q' + r')
    (hr : Γ ⊢[PRAAx] lt r K) (hr' : Γ ⊢[PRAAx] lt r' K) :
    Γ ⊢[PRAAx] (q ≐ q') ⋏ (r ≐ r') := by
  -- From q < q' derive K ≤ r, contradicting r < K.
  have key : ∀ {Δ : List (Fm PTm n)} {q₁ q₂ r₁ r₂ : PTm n}, (Δ ⊢[PRAAx] K * q₁ + r₁ ≐ K * q₂ + r₂) →
      (Δ ⊢[PRAAx] lt r₁ K) → (Δ ⊢[PRAAx] lt q₁ q₂) → (Δ ⊢[PRAAx] Fm.bot) := by
    intro Δ q₁ q₂ r₁ r₂ he h₁ hq
    refine le_lt_absurd _ (a := K) (b := r₁) ?_ h₁
    refine le_of_eq_add (d := K * monus q₂ (succ q₁) + r₂) ?_
    ipra_lc natEq he + 𝔞 K * natEq (eq_add_of_le hq)
  have hq : Γ ⊢[PRAAx] q ≐ q' := by
    refine .orE (lt_or_le q q') (.botE _ (key h.wk hr.wk Prf.hyp0)) ?_
    refine .orE (lt_or_le q' q) (.botE _ (key h.wk.wk.eqSymm hr'.wk.wk Prf.hyp0)) ?_
    exact le_antisymm Prf.hyp0 Prf.hyp1
  refine .andI hq (add_left_cancel (a := K * q) (h.eqTrans (congrAdd (congrMul (.eqRefl _) hq.eqSymm)
    (.eqRefl _))))

/-- Uniqueness at a divisor known to be a successor. -/
theorem div_mod_unique_at {x d c q r : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (hx : Γ ⊢[PRAAx] x ≐ d * q + r) (hr : Γ ⊢[PRAAx] lt r d) :
    Γ ⊢[PRAAx] (quo x d ≐ q) ⋏ (rem x d ≐ r) := by
  have div := div_mod_at (x := x) hd
  exact euclid_unique ((Prf.andE₁ div).eqSymm.eqTrans hx) (Prf.andE₂ div) hr

/-- `z = Kq + r` with `r < K` gives `quo z = q` and `rem z = r`, for `K = S K'`. -/
theorem div_mod_unique {z q r K' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ succ K' * q + r)
    (hr : Γ ⊢[PRAAx] lt r (succ K')) :
    Γ ⊢[PRAAx] (quo z (succ K') ≐ q) ⋏ (rem z (succ K') ≐ r) :=
  div_mod_unique_at (.eqRefl _) hz hr

/-! ## Order bounds for the quotient -/

namespace Division

/-- The only possible remainder modulo one is zero. -/
theorem rem_by_one (x : PTm n) : Γ ⊢[PRAAx] rem x one ≐ zero :=
  le_antisymm (Order.le_of_lt_succ (div_mod x zero).andE₂) (zero_le _)

/-- The multiple selected by division is at most the dividend. -/
theorem mul_quo_le {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] le (d * quo x d) x :=
  le_of_eq_add (Prf.andE₁ (div_mod_at hd))

theorem quo_mul_le {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] le (quo x d * d) x :=
  le_congr (mul_comm _ _) (.eqRefl _) (mul_quo_le hd)

/-- The next multiple is strictly above the dividend. -/
theorem lt_mul_succ_quo {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] lt x (d * succ (quo x d)) := by
  have div := div_mod_at (x := x) hd
  have shift := (congrSucc (Prf.andE₁ div)).eqTrans (add_succ _ _).eqSymm
  exact le_congr shift.eqSymm (mul_succ _ _).eqSymm (add_le_add_left _ (Prf.andE₂ div))

theorem le_quo_of_mul_le {x d c q : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] le (d * q) x) : Γ ⊢[PRAAx] le q (quo x d) := by
  refine .orE (lt_or_le (quo x d) q) ?_ Prf.hyp0
  exact le_lt_absurd _ h.wk (lt_of_lt_of_le (lt_mul_succ_quo hd.wk) (mul_le_mul_left d Prf.hyp0))

theorem quo_lt_of_lt_mul {x d c q : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] lt x (d * q)) : Γ ⊢[PRAAx] lt (quo x d) q := by
  refine .orE (lt_or_le (quo x d) q) Prf.hyp0 ?_
  exact le_lt_absurd _ (le_trans (mul_le_mul_left d Prf.hyp0) (mul_quo_le hd.wk)) h.wk

/-- A quotient lower bound gives the corresponding lower bound on the dividend. -/
theorem mul_le_of_le_quo {x d c q : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] le q (quo x d)) : Γ ⊢[PRAAx] le (d * q) x :=
  le_trans (mul_le_mul_left d h) (mul_quo_le hd)

/-- A strict quotient upper bound gives the corresponding strict bound on the dividend. -/
theorem lt_mul_of_quo_lt {x d c q : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] lt (quo x d) q) : Γ ⊢[PRAAx] lt x (d * q) :=
  lt_of_lt_of_le (lt_mul_succ_quo hd) (mul_le_mul_left d h)

theorem quo_mono {x y d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (quo x d) (quo y d) :=
  le_quo_of_mul_le hd (le_trans (mul_quo_le hd) h)

theorem quo_le_self {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] le (quo x d) x := by
  have hd1 := Order.zero_lt_of_eq_succ hd
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo x d) hd1)) (mul_quo_le hd)

theorem quo_eq_mul {x d c q : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] x ≐ d * q) : Γ ⊢[PRAAx] quo x d ≐ q :=
  Prf.andE₁ (div_mod_unique_at hd (h.eqTrans (add_zero _).eqSymm)
    (Order.zero_lt_of_eq_succ hd))

private theorem mul_eq_succ {d e c f : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (he : Γ ⊢[PRAAx] e ≐ succ f) : Γ ⊢[PRAAx] d * e ≐ succ (succ c * f + c) :=
  (congrMul hd he).eqTrans ((mul_succ _ _).eqTrans (add_succ _ _))

/-- Two successive divisions give the quotient and the mixed-radix remainder for the product. -/
theorem div_mod_mul {x d e c f : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (he : Γ ⊢[PRAAx] e ≐ succ f) :
    Γ ⊢[PRAAx] (quo x (d * e) ≐ quo (quo x d) e) ⋏
      (rem x (d * e) ≐ d * rem (quo x d) e + rem x d) := by
  have hd' := div_mod_at (x := x) hd
  have he' := div_mod_at (x := quo x d) he
  refine div_mod_unique_at (mul_eq_succ hd he) ?_ ?_
  · exact (Prf.andE₁ hd').eqTrans
      ((congrAdd (congrMul (.eqRefl _) (Prf.andE₁ he')) (.eqRefl _)).eqTrans
        ((congrAdd (mul_add _ _ _) (.eqRefl _)).eqTrans
          ((add_assoc _ _ _).eqTrans (congrAdd (mul_assoc _ _ _).eqSymm (.eqRefl _)))))
  · exact lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _)
      (Order.mul_add_lt_mul (Prf.andE₂ he') (Prf.andE₂ hd'))

/-- Positive simultaneous scaling leaves the quotient unchanged and scales the remainder. -/
theorem div_mod_scale {x d k c f : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (hk : Γ ⊢[PRAAx] k ≐ succ f) :
    Γ ⊢[PRAAx] (quo (k * x) (k * d) ≐ quo x d) ⋏ (rem (k * x) (k * d) ≐ k * rem x d) := by
  have div := div_mod_at (x := x) hd
  refine div_mod_unique_at (mul_eq_succ hk hd) ?_ ?_
  · exact (congrMul (.eqRefl k) div.andE₁).eqTrans
      ((mul_add _ _ _).eqTrans (congrAdd (mul_assoc _ _ _).eqSymm (.eqRefl _)))
  · exact Order.mul_lt_mul_left (Order.zero_lt_of_eq_succ hk) div.andE₂

/-- Dividing a scaled dividend by the equally scaled divisor preserves the quotient. -/
theorem quo_mul_mul {x d k c f : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (hk : Γ ⊢[PRAAx] k ≐ succ f) : Γ ⊢[PRAAx] quo (k * x) (k * d) ≐ quo x d :=
  (div_mod_scale hd hk).andE₁

/-- The remainder scales even if the factor or the modulus is zero. -/
theorem rem_scale (s x m : PTm n) : Γ ⊢[PRAAx] rem (s * x) (s * m) ≐ s * rem x m := by
  refine .orE (zero_or_succ s) ?_ (.orE (zero_or_succ m) ?_ ?_)
  · exact ((rem_of_eq (mul_eq_zero_of_left Prf.hyp0)).eqTrans (rem_zero _)).eqTrans
      (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · exact ((congrAp2 remF (.eqRefl _) (mul_eq_zero_of_right Prf.hyp0)).eqTrans (rem_by_zero _)).eqTrans
      (congrMul (.eqRefl s) ((congrAp2 remF (.eqRefl x) Prf.hyp0).eqTrans (rem_by_zero x)).eqSymm)
  · exact (div_mod_scale (c := pred m) (f := pred s) Prf.hyp0 Prf.hyp1).andE₂

/-- Right-hand scaling of the remainder, including zero factors and moduli. -/
theorem rem_scale_right (s x m : PTm n) : Γ ⊢[PRAAx] rem (x * s) (m * s) ≐ rem x m * s :=
  (congrAp2 remF (mul_comm x s) (mul_comm m s)).eqTrans
    ((rem_scale s x m).eqTrans (mul_comm s _))

/-- Adding a multiple of a positive divisor translates the quotient and preserves the remainder. -/
theorem div_mod_add_mul {x d c k : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] (quo (x + d * k) d ≐ quo x d + k) ⋏ (rem (x + d * k) d ≐ rem x d) := by
  have div := div_mod_at (x := x) hd
  refine div_mod_unique_at hd ?_ (Prf.andE₂ div)
  ipra_lc natEq div.andE₁

/-- Adding a multiple of the divisor preserves the residue, even modulo zero. -/
theorem rem_add_mul (x d k : PTm n) : Γ ⊢[PRAAx] rem (x + d * k) d ≐ rem x d := by
  refine .orE (zero_or_succ d) ?_ (div_mod_add_mul (x := x) (d := d) (k := k) (c := pred d) Prf.hyp0).andE₂
  exact rem_of_eq ((congrAdd (.eqRefl x) (mul_eq_zero_of_left Prf.hyp0)).eqTrans (add_zero x))

/-- An equality after adding multiples gives a congruence, even at modulus zero. -/
theorem rem_eq_of_add_mul_eq {x y d i j : PTm n} (h : Γ ⊢[PRAAx] x + d * i ≐ y + d * j) :
    Γ ⊢[PRAAx] rem x d ≐ rem y d :=
  (rem_add_mul x d i).eqSymm.eqTrans ((rem_of_eq h).eqTrans (rem_add_mul y d j))

/-- Exchanging the computed quotients turns a congruence into an equality. -/
theorem add_mul_eq_of_rem_eq {x y d : PTm n} (h : Γ ⊢[PRAAx] rem x d ≐ rem y d) :
    Γ ⊢[PRAAx] x + d * quo y d ≐ y + d * quo x d := by
  ipra_lc natEq (div_mod_eq x d) - natEq (div_mod_eq y d) + natEq h

/-- Addition preserves congruences at every modulus, including zero. -/
theorem rem_add_congr_all {x x' y y' d : PTm n}
    (hx : Γ ⊢[PRAAx] rem x d ≐ rem x' d) (hy : Γ ⊢[PRAAx] rem y d ≐ rem y' d) :
    Γ ⊢[PRAAx] rem (x + y) d ≐ rem (x' + y') d := by
  refine rem_eq_of_add_mul_eq (i := quo x' d + quo y' d) (j := quo x d + quo y d) ?_
  ipra_lc natEq (add_mul_eq_of_rem_eq hx) + natEq (add_mul_eq_of_rem_eq hy)

/-- Multiply the two balances by `y` and `x'` so their common term `x' * y` cancels. -/
theorem rem_mul_congr_all {x x' y y' d : PTm n}
    (hx : Γ ⊢[PRAAx] rem x d ≐ rem x' d) (hy : Γ ⊢[PRAAx] rem y d ≐ rem y' d) :
    Γ ⊢[PRAAx] rem (x * y) d ≐ rem (x' * y') d := by
  refine rem_eq_of_add_mul_eq (i := y * quo x' d + x' * quo y' d) (j := y * quo x d + x' * quo y d) ?_
  ipra_lc 𝔞 y * natEq (add_mul_eq_of_rem_eq hx) + 𝔞 x' * natEq (add_mul_eq_of_rem_eq hy)

/-- A dividend below a positive divisor has quotient zero and is its own remainder. -/
theorem div_mod_of_lt {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] lt x d) : Γ ⊢[PRAAx] (quo x d ≐ zero) ⋏ (rem x d ≐ x) :=
  div_mod_unique_at hd
    ((zero_add x).eqSymm.eqTrans (congrAdd (mul_zero d).eqSymm (.eqRefl x))) h

/-- Reducing modulo a multiple does not affect the remainder modulo its factor.
This includes `M = 0` and `d = 0` because reduction modulo zero fixes the dividend. -/
theorem rem_rem_of_factor {x d M k : PTm n} (factor : Γ ⊢[PRAAx] M ≐ d * k) :
    Γ ⊢[PRAAx] rem (rem x M) d ≐ rem x d := by
  refine rem_eq_of_add_mul_eq (i := k * quo x M) (j := zero) ?_
  ipra_lc -natEq (div_mod_eq x M) - 𝔞 (quo x M) * natEq factor

/-- Reducing first modulo a positive multiple of `d` preserves the residue modulo `d`. -/
theorem rem_rem_of_mul {x d M k c e : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (hM : Γ ⊢[PRAAx] M ≐ succ e) (factor : Γ ⊢[PRAAx] M ≐ d * k) :
    Γ ⊢[PRAAx] rem (rem x M) d ≐ rem x d :=
  let _ := hd
  let _ := hM
  rem_rem_of_factor factor

/-- Taking the remainder again modulo the same positive divisor leaves it unchanged. -/
theorem rem_idempotent {x d c : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c) :
    Γ ⊢[PRAAx] rem (rem x d) d ≐ rem x d :=
  Prf.andE₂ (div_mod_of_lt hd (Prf.andE₂ (div_mod_at hd)))

end Division

end LeanProofs.IPRA

export_ipra Division (rem_by_zero)
