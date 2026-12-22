import IPRADerivations.Core.Division
import IPRADerivations.Core.Signum
import IPRADerivations.Core.LinearCombination

/-!
# Divisibility and the Euclidean algorithm in iPRA

`dvd d x` is the quantifier-free formula `rem x d = 0`. The module derives

* `dvd_of_multiple` and `factor_of_dvd`, the two directions of divisibility
  as exact multiplication, with `quo x d` as a computed factor even for `d = 0`,
* reflexivity, transitivity and closure under sums, differences and multiples for all divisors,
* the Euclidean algorithm as a simultaneous recursion
  `(x₀, y₀) = (a, b)`, `(x_{k+1}, y_{k+1}) = (y_k, x_k mod y_k)` if `y_k ≠ 0`, unchanged
  otherwise, with `y_{b+1} = 0`;
* `Gcd.gcd_dvd_all` and `gcd_greatest_of_dvd` characterize the gcd by divisibility,
  including at zero. Mutual divisibility gives equality by `dvd_antisymm`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open Syn
open scoped Fm Atoms
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Divisibility -/

/-- `d ∣ x`. -/
abbrev dvd (d x : PTm n) : Fm PTm n := rem x d ≐ zero

/-- Shift a divisibility derivation into a context with one fresh variable. -/
theorem Gcd.shift_dvd {d x : PTm n} (h : Γ ⊢[PRAAx] dvd d x) :
    Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift d) (Syn.shift x) := by
  simpa only [dvd, Syn.shift, subst_ap2, ConciseIPRA.PTm.subst_zero] using Order.shift_eq h

theorem dvd_congr {d x x' : PTm n} (h : Γ ⊢[PRAAx] x ≐ x') (hx : Γ ⊢[PRAAx] dvd d x) :
    Γ ⊢[PRAAx] dvd d x' :=
  (rem_of_eq h.eqSymm).eqTrans hx

/-- An explicit factorization implies divisibility, even if the divisor is zero. -/
theorem dvd_of_multiple {d x k : PTm n} (h : Γ ⊢[PRAAx] x ≐ d * k) : Γ ⊢[PRAAx] dvd d x :=
  dvd_congr ((zero_add _).eqTrans h.eqSymm) ((Division.rem_add_mul zero d k).eqTrans (rem_zero d))

/-- The computed quotient is a factor for any exact division. -/
theorem factor_of_dvd {d x : PTm n} (h : Γ ⊢[PRAAx] dvd d x) : Γ ⊢[PRAAx] x ≐ d * quo x d :=
  (div_mod_eq x d).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))

/-- Opposite residues have the same square. This uses only the factorization of their sum. -/
theorem rem_square_of_dvd_add {x y d : PTm n} (h : Γ ⊢[PRAAx] dvd d (x + y)) :
    Γ ⊢[PRAAx] rem (x * x) d ≐ rem (y * y) d := by
  refine Division.rem_eq_of_add_mul_eq (i := y * quo (x+y) d) (j := x * quo (x+y) d) ?_
  ipra_lc (𝔞 x - 𝔞 y) * natEq (factor_of_dvd h)

theorem dvd_refl (d : PTm n) : Γ ⊢[PRAAx] dvd d d :=
  dvd_of_multiple ((mul_comm d one).eqTrans (one_mul d)).eqSymm

/-- Adding any term divisible by `d` preserves the residue modulo `d`. -/
theorem rem_add_of_dvd {d y : PTm n} (x : PTm n) (hy : Γ ⊢[PRAAx] dvd d y) :
    Γ ⊢[PRAAx] rem (x + y) d ≐ rem x d :=
  (rem_of_eq (congrAdd (.eqRefl x) (factor_of_dvd hy))).eqTrans (Division.rem_add_mul _ _ _)

/-- A divisor sees the same residue before or after reduction by the larger modulus. -/
theorem rem_rem_of_dvd {x d M : PTm n} (h : Γ ⊢[PRAAx] dvd d M) :
    Γ ⊢[PRAAx] rem (rem x M) d ≐ rem x d :=
  Division.rem_rem_of_factor (factor_of_dvd h)

/-- A congruence descends to every divisor of its modulus, including at modulus zero. -/
theorem rem_congr_of_dvd {x y d M : PTm n} (hd : Γ ⊢[PRAAx] dvd d M)
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) : Γ ⊢[PRAAx] rem x d ≐ rem y d :=
  (rem_rem_of_dvd hd).eqSymm.eqTrans ((rem_of_eq h).eqTrans (rem_rem_of_dvd hd))

theorem dvd_add_all {d x y : PTm n} (hx : Γ ⊢[PRAAx] dvd d x) (hy : Γ ⊢[PRAAx] dvd d y) :
    Γ ⊢[PRAAx] dvd d (x + y) :=
  (rem_add_of_dvd x hy).eqTrans hx

theorem dvd_sub_all {d x y : PTm n} (hxy : Γ ⊢[PRAAx] dvd d (x + y)) (hy : Γ ⊢[PRAAx] dvd d y) :
    Γ ⊢[PRAAx] dvd d x :=
  (rem_add_of_dvd x hy).eqSymm.eqTrans hxy

theorem dvd_mul_all {d x : PTm n} (c : PTm n) (hx : Γ ⊢[PRAAx] dvd d x) :
    Γ ⊢[PRAAx] dvd d (x * c) :=
  dvd_of_multiple ((congrMul (factor_of_dvd hx) (.eqRefl c)).eqTrans (mul_assoc _ _ _))

/-- Divisibility is transitive, zero divisors included. -/
theorem dvd_trans_all {k : ℕ} {Γ : List (Fm PTm k)} {d e z : PTm k}
    (h₁ : Γ ⊢[PRAAx] dvd d e) (h₂ : Γ ⊢[PRAAx] dvd e z) : Γ ⊢[PRAAx] dvd d z :=
  dvd_congr (factor_of_dvd h₂).eqSymm (dvd_mul_all _ h₁)

/-! ## Successor divisors -/

theorem dvd_of_eq {d' x w : PTm n} (h : Γ ⊢[PRAAx] x ≐ succ d' * w) : Γ ⊢[PRAAx] dvd (succ d') x :=
  dvd_of_multiple h

theorem eq_of_dvd {d' x : PTm n} (h : Γ ⊢[PRAAx] dvd (succ d') x) :
    Γ ⊢[PRAAx] x ≐ succ d' * quo x (succ d') := factor_of_dvd h

theorem dvd_zero (d' : PTm n) : Γ ⊢[PRAAx] dvd (succ d') zero := rem_zero _

theorem dvd_self (d' : PTm n) : Γ ⊢[PRAAx] dvd (succ d') (succ d') := dvd_refl (succ d')

theorem dvd_add {d' x y : PTm n} (hx : Γ ⊢[PRAAx] dvd (succ d') x) (hy : Γ ⊢[PRAAx] dvd (succ d') y) :
    Γ ⊢[PRAAx] dvd (succ d') (x + y) := dvd_add_all hx hy

theorem dvd_mul {d' x : PTm n} (c : PTm n) (hx : Γ ⊢[PRAAx] dvd (succ d') x) :
    Γ ⊢[PRAAx] dvd (succ d') (x * c) := dvd_mul_all c hx

theorem dvd_congr_left {Δ : List (Fm PTm n)} {d d' x : PTm n} (h : Δ ⊢[PRAAx] d ≐ d')
    (hx : Δ ⊢[PRAAx] dvd d x) : Δ ⊢[PRAAx] dvd d' x :=
  (congrAp2 remF (.eqRefl _) h.eqSymm).eqTrans hx

/-- Products preserve divisibility in both arguments, even at zero. -/
theorem dvd_mul_pair {a b x y : PTm n} (ha : Γ ⊢[PRAAx] dvd a x) (hb : Γ ⊢[PRAAx] dvd b y) :
    Γ ⊢[PRAAx] dvd (a * b) (x * y) :=
  dvd_of_multiple (k := quo x a * quo y b)
    ((congrMul (factor_of_dvd ha) (factor_of_dvd hb)).eqTrans (by ipra_ring))

/-- Cancellation of a positive factor in `≤`. -/
theorem mul_le_cancel {d' a b : PTm n} (h : Γ ⊢[PRAAx] le (succ d' * a) (succ d' * b)) :
    Γ ⊢[PRAAx] le a b :=
  .orE (lt_or_le b a)
    (le_lt_absurd _ h.wk (Order.mul_lt_mul_left (Order.succ_le_succ (zero_le d')) Prf.hyp0))
    Prf.hyp0

/-- Cancel a factor known to be a successor. -/
theorem mul_le_cancel_at {d c a b : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] le (d * a) (d * b)) : Γ ⊢[PRAAx] le a b :=
  mul_le_cancel (le_congr (congrMul hd (.eqRefl _)) (congrMul hd (.eqRefl _)) h)

/-- Cancel the same positive factor in an equality of products. -/
theorem mul_eq_cancel_at {d c a b : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ c)
    (h : Γ ⊢[PRAAx] d * a ≐ d * b) : Γ ⊢[PRAAx] a ≐ b :=
  le_antisymm (mul_le_cancel_at hd (le_congr (.eqRefl _) h (le_refl _)))
    (mul_le_cancel_at hd (le_congr (.eqRefl _) h.eqSymm (le_refl _)))

/-- `d ∣ x + y` and `d ∣ y` give `d ∣ x`. -/
theorem dvd_sub {d' x y : PTm n} (hxy : Γ ⊢[PRAAx] dvd (succ d') (x + y))
    (hy : Γ ⊢[PRAAx] dvd (succ d') y) : Γ ⊢[PRAAx] dvd (succ d') x := dvd_sub_all hxy hy

/-! ## The Euclidean algorithm -/

/-- Step variables: `0 = k`, `1 = x_k`, `2 = y_k`, `3 = a`, `4 = b`. -/
abbrev eStepX : PTm 5 := sg (var 2) * var 2 + monus one (sg (var 2)) * var 1
abbrev eStepY : PTm 5 := sg (var 2) * rem (var 1) (var 2)

/-- `x_k(a, b)` and `y_k(a, b)`. -/
abbrev ex (k : PTm n) (ps : Fin 2 → PTm n) : PTm n := sim₁ (var 0) (var 1) eStepX eStepY k ps
abbrev ey (k : PTm n) (ps : Fin 2 → PTm n) : PTm n := sim₂ (var 0) (var 1) eStepX eStepY k ps

theorem ex_succ (k : PTm n) (ps : Fin 2 → PTm n) :
    Γ ⊢[PRAAx] ex (succ k) ps ≐ sg (ey k ps) * ey k ps + monus one (sg (ey k ps)) * ex k ps := by
  have h := sim₁_succ (Γ := Γ) (var 0) (var 1) eStepX eStepY ps k
  simp only [PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Fin.cases_zero, finCases_one, finCases_two] at h
  exact h

theorem ey_succ (k : PTm n) (ps : Fin 2 → PTm n) :
    Γ ⊢[PRAAx] ey (succ k) ps ≐ sg (ey k ps) * rem (ex k ps) (ey k ps) := by
  have h := sim₂_succ (Γ := Γ) (var 0) (var 1) eStepX eStepY ps k
  simp only [PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap2, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Fin.cases_zero, finCases_one, finCases_two] at h
  exact h

/-- When `y_k = 0` the state is unchanged; when `y_k = S c`, it is `(y_k, x_k mod y_k)`. -/
theorem e_step_zero {k : PTm n} {ps : Fin 2 → PTm n} (h : Γ ⊢[PRAAx] ey k ps ≐ zero) :
    Γ ⊢[PRAAx] (ex (succ k) ps ≐ ex k ps) ⋏ (ey (succ k) ps ≐ zero) := by
  have hs : Γ ⊢[PRAAx] sg (ey k ps) ≐ zero :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqTrans sg_zero
  refine .andI ((ex_succ k ps).eqTrans ?_) ((ey_succ k ps).eqTrans ?_)
  · refine (congrAdd (congrMul hs (.eqRefl _)) (congrMul ((congrMonus (.eqRefl _) hs).eqTrans
      (monus_zero _)) (.eqRefl _))).eqTrans ?_
    exact (congrAdd (zero_mul _) (one_mul _)).eqTrans (zero_add _)
  · exact mul_eq_zero_of_left hs

theorem e_step_succ {k c : PTm n} {ps : Fin 2 → PTm n} (h : Γ ⊢[PRAAx] ey k ps ≐ succ c) :
    Γ ⊢[PRAAx] (ex (succ k) ps ≐ ey k ps) ⋏ (ey (succ k) ps ≐ rem (ex k ps) (ey k ps)) := by
  have hs : Γ ⊢[PRAAx] sg (ey k ps) ≐ one :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqTrans (sg_succ _)
  refine .andI ((ex_succ k ps).eqTrans ?_) ((ey_succ k ps).eqTrans ?_)
  · refine (congrAdd (congrMul hs (.eqRefl _)) (congrMul ((congrMonus (.eqRefl _) hs).eqTrans
      (monus_self _)) (.eqRefl _))).eqTrans ?_
    exact (congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)
  · exact (congrMul hs (.eqRefl _)).eqTrans (one_mul _)

@[simp] theorem subst_ex2 {m : ℕ} (σ : Fin n → PTm m) (k a b : PTm n) :
    Syn.subst σ (ex k ![a, b]) = ex (Syn.subst σ k) ![Syn.subst σ a, Syn.subst σ b] := by
  rw [subst_sim₁]; congr 1; funext i; fin_cases i <;> rfl

@[simp] theorem subst_ey2 {m : ℕ} (σ : Fin n → PTm m) (k a b : PTm n) :
    Syn.subst σ (ey k ![a, b]) = ey (Syn.subst σ k) ![Syn.subst σ a, Syn.subst σ b] := by
  rw [subst_sim₂]; congr 1; funext i; fin_cases i <;> rfl

theorem ex_zero (a b : PTm n) : Γ ⊢[PRAAx] ex zero ![a, b] ≐ a := by
  simpa using sim₁_zero (Γ := Γ) (var 0) (var 1) eStepX eStepY ![a, b]

theorem ey_zero (a b : PTm n) : Γ ⊢[PRAAx] ey zero ![a, b] ≐ b := by
  simpa using sim₂_zero (Γ := Γ) (var 0) (var 1) eStepX eStepY ![a, b]

/-! ## Common divisors are preserved -/

section Invariant

/-- Variables: `0 = k`, `1 = a`, `2 = b`, `3 = d'` with `d = S d'`. -/
abbrev X : PTm 4 := ex (var 0) ![var 1, var 2]
abbrev Y : PTm 4 := ey (var 0) ![var 1, var 2]
abbrev D : PTm 4 := succ (var 3)

abbrev commonInv : Fm PTm 4 :=
  ((dvd D (var 1) ⋏ dvd D (var 2)) ⟶ (dvd D X ⋏ dvd D Y)) ⋏
    ((dvd D X ⋏ dvd D Y) ⟶ (dvd D (var 1) ⋏ dvd D (var 2)))

private abbrev X' : PTm 4 := ex (succ (var 0)) ![var 1, var 2]
private abbrev Y' : PTm 4 := ey (succ (var 0)) ![var 1, var 2]

theorem common_invariant : ([] : List (Fm PTm 4)) ⊢[PRAAx] commonInv := by
  ipra_ind (⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩) [subst_ap2, subst_ex2,
      subst_ey2]
  · refine .andI (.impI (.andI ?_ ?_)) (.impI (.andI ?_ ?_))
    · exact dvd_congr (ex_zero _ _).eqSymm (Prf.andE₁ Prf.hyp0)
    · exact dvd_congr (ey_zero _ _).eqSymm (Prf.andE₂ Prf.hyp0)
    · exact dvd_congr (ex_zero _ _) (Prf.andE₁ Prf.hyp0)
    · exact dvd_congr (ey_zero _ _) (Prf.andE₂ Prf.hyp0)
  · have hF : [commonInv] ⊢[PRAAx] (dvd D (var 1) ⋏ dvd D (var 2)) ⟶ (dvd D X ⋏ dvd D Y) :=
      .andE₁ Prf.hyp0
    have hB : [commonInv] ⊢[PRAAx] (dvd D X ⋏ dvd D Y) ⟶ (dvd D (var 1) ⋏ dvd D (var 2)) :=
      .andE₂ Prf.hyp0
    refine .orE (zero_or_succ Y) ?_ ?_
    · -- y_k = 0: the state is unchanged.
      have hs := e_step_zero (Γ := (Y ≐ zero) :: [commonInv]) Prf.hyp0
      refine .andI (.impI (.andI ?_ ?_)) (.impI (.andI ?_ ?_))
      · exact dvd_congr (Prf.andE₁ hs.wk).eqSymm (Prf.andE₁ (.impE hF.wk.wk Prf.hyp0))
      · exact dvd_congr (Prf.andE₂ hs.wk).eqSymm (dvd_zero _)
      · refine Prf.andE₁ (.impE hB.wk.wk (.andI ?_ ?_))
        · exact dvd_congr (Prf.andE₁ hs.wk) (Prf.andE₁ Prf.hyp0)
        · exact dvd_congr Prf.hyp1.eqSymm (dvd_zero _)
      · refine Prf.andE₂ (.impE hB.wk.wk (.andI ?_ ?_))
        · exact dvd_congr (Prf.andE₁ hs.wk) (Prf.andE₁ Prf.hyp0)
        · exact dvd_congr Prf.hyp1.eqSymm (dvd_zero _)
    · -- y_k = S c: the state becomes (y_k, x_k mod y_k).
      have hs := e_step_succ (Γ := (Y ≐ succ (pred Y)) :: [commonInv]) Prf.hyp0
      have hd := div_mod_at (x := X) (Γ := (Y ≐ succ (pred Y)) :: [commonInv]) Prf.hyp0
      -- x = r + y q.
      have hx : ((Y ≐ succ (pred Y)) :: [commonInv]) ⊢[PRAAx] rem X Y + Y * quo X Y ≐ X :=
        (add_comm _ _).eqTrans (Prf.andE₁ hd).eqSymm
      refine .andI (.impI ?_) (.impI ?_)
      · have h : ((dvd D (var 1) ⋏ dvd D (var 2)) :: (Y ≐ succ (pred Y)) :: [commonInv]) ⊢[PRAAx]
            dvd D X ⋏ dvd D Y := Prf.impE hF.wk.wk Prf.hyp0
        refine .andI (dvd_congr (Prf.andE₁ hs.wk).eqSymm (Prf.andE₂ h)) ?_
        refine dvd_congr (Prf.andE₂ hs.wk).eqSymm (dvd_sub (y := Y * quo X Y) ?_ (dvd_mul _ (Prf.andE₂ h)))
        exact dvd_congr hx.wk.eqSymm (Prf.andE₁ h)
      · have hy : ((dvd D X' ⋏ dvd D Y') :: (Y ≐ succ (pred Y)) :: [commonInv]) ⊢[PRAAx] dvd D Y :=
          dvd_congr (Prf.andE₁ hs.wk) (Prf.andE₁ Prf.hyp0)
        have hr : ((dvd D X' ⋏ dvd D Y') :: (Y ≐ succ (pred Y)) :: [commonInv]) ⊢[PRAAx]
            dvd D (rem X Y) := dvd_congr (Prf.andE₂ hs.wk) (Prf.andE₂ Prf.hyp0)
        refine .impE hB.wk.wk (.andI ?_ hy)
        exact dvd_congr hx.wk (dvd_add hr (dvd_mul _ hy))

end Invariant

/-! ## Termination and the gcd theorem -/

section GcdTheorem

/-- Variables: `0 = k`, `1 = a`, `2 = b`. -/
abbrev Y₃ : PTm 3 := ey (var 0) ![var 1, var 2]

abbrev terminationInv : Fm PTm 3 := (Y₃ ≐ zero) ⋎ le (Y₃ + var 0) (var 2)

theorem termination_invariant : ([] : List (Fm PTm 3)) ⊢[PRAAx] terminationInv := by
  ipra_ind (⟨trivial, le_QF _ _⟩) [subst_le, subst_ey2]
  · exact .orI₂ (le_congr ((ey_zero _ _).eqSymm.eqTrans (add_zero _).eqSymm) (.eqRefl _) (le_refl _))
  · refine .orE (zero_or_succ Y₃) ?_ ?_
    · exact .orI₁ (Prf.andE₂ (e_step_zero Prf.hyp0))
    · have hs := e_step_succ (Γ := (Y₃ ≐ succ (pred Y₃)) :: [terminationInv]) Prf.hyp0
      have hd := div_mod_at (x := ex (var 0) ![var 1, var 2])
        (Γ := (Y₃ ≐ succ (pred Y₃)) :: [terminationInv]) Prf.hyp0
      refine .orE (Prf.hyp1 : ((Y₃ ≐ succ (pred Y₃)) :: [terminationInv]) ⊢[PRAAx] terminationInv) ?_ ?_
      · exact .botE _ (succ_ne_zero (a := pred Y₃) (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
      · refine .orI₂ (le_trans ?_ Prf.hyp0)
        refine le_congr ?_ (.eqRefl _) (add_le_add_right (var 0) (Prf.andE₂ hd).wk)
        exact (succ_add _ _).eqTrans ((add_succ _ _).eqSymm.eqTrans
          (congrAdd (Prf.andE₂ hs.wk).eqSymm (.eqRefl _)))

/-- `y_{b+1} = 0`: the algorithm stops within `b + 1` steps. Variables `0 = a`, `1 = b`. -/
theorem euclid_terminates :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] ey (succ (var 1)) ![var 0, var 1] ≐ zero := by
  have h := inst (Γ := ([] : List (Fm PTm 2))) termination_invariant
    (![succ (var 1), var 0, var 1] : Fin 3 → PTm 2)
  simp only [Fm.subst_or, Fm.subst_eq, subst_le, PTm.subst_add, subst_ey2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ConciseIPRA.PTm.subst_zero] at h
  refine .orE h Prf.hyp0 ?_
  exact not_succ_le_self _ _ (le_trans (le_add_left _ _) Prf.hyp0)

/-- `gcd(a, b) = x_{b+1}`. -/
abbrev gcd (a b : PTm n) : PTm n := ex (succ b) ![a, b]

/-- Substitution commutes with both inputs to the Euclidean algorithm. -/
theorem Gcd.subst_gcd {r : ℕ} (σ : Fin n → PTm r) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd, subst_ex2, ConciseIPRA.PTm.subst_succ]

/-- Equal inputs give equal gcds. -/
theorem Gcd.congrGcd {a a' b b' : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] gcd a b ≐ gcd a' b' := by
  simpa only [Gcd.subst_gcd, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    Prf.eqCongr (Ax := PRAAx) (Γ := Γ) (gcd (var 0) (var 1) : PTm 2) (σ := ![a, b]) (σ' := ![a', b'])
      (fun j => by fin_cases j <;> assumption)

/-- With zero as the second input the first Euclidean step does nothing. -/
theorem Gcd.gcd_zero_right (a : PTm n) : Γ ⊢[PRAAx] gcd a zero ≐ a :=
  (e_step_zero (ey_zero (Γ := Γ) a (zero : PTm n))).andE₁.eqTrans (ex_zero a zero)

/-- Shift a derivation of coprimality into a context with one fresh variable. -/
theorem Gcd.shift_coprime {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift a) (Syn.shift b) ≐ one := by
  simpa only [Syn.shift, Gcd.subst_gcd, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    using Order.shift_eq h

/-! ## The gcd theorems at arbitrary terms -/

theorem common_at (a b d' k : PTm n) :
    Γ ⊢[PRAAx] ((dvd (succ d') a ⋏ dvd (succ d') b) ⟶ (dvd (succ d') (ex k ![a, b]) ⋏ dvd (succ d') (ey k ![a, b]))) ⋏
      ((dvd (succ d') (ex k ![a, b]) ⋏ dvd (succ d') (ey k ![a, b])) ⟶ (dvd (succ d') a ⋏ dvd (succ d') b)) := by
  have h := inst (Γ := Γ) common_invariant (![k, a, b, d'] : Fin 4 → PTm n)
  simp only [Fm.subst_and, Fm.subst_imp, Fm.subst_eq, subst_ap2, subst_ex2, subst_ey2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] at h
  exact h

theorem terminates_at (a b : PTm n) : Γ ⊢[PRAAx] ey (succ b) ![a, b] ≐ zero := by
  have h := inst (Γ := Γ) euclid_terminates (![a, b] : Fin 2 → PTm n)
  simp only [Fm.subst_eq, subst_ey2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h
  exact h

theorem gcd_greatest_at {a b d' : PTm n} (ha : Γ ⊢[PRAAx] dvd (succ d') a) (hb : Γ ⊢[PRAAx] dvd (succ d') b) :
    Γ ⊢[PRAAx] dvd (succ d') (gcd a b) :=
  Prf.andE₁ (.impE (Prf.andE₁ (common_at a b d' (succ b))) (.andI ha hb))

/-- A positive divisor of the gcd divides both inputs. -/
theorem Gcd.divides_inputs {a b d : PTm n} (h : Γ ⊢[PRAAx] dvd (succ d) (gcd a b)) :
    Γ ⊢[PRAAx] dvd (succ d) a ⋏ dvd (succ d) b :=
  .impE (Prf.andE₂ (common_at a b d (succ b)))
    (.andI h (dvd_congr (terminates_at a b).eqSymm (dvd_zero d)))

theorem gcd_dvd_at {a b : PTm n} (hg : Γ ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b))) :
    Γ ⊢[PRAAx] dvd (gcd a b) a ⋏ dvd (gcd a b) b := by
  have hab := Gcd.divides_inputs (dvd_congr hg.eqSymm (dvd_self (pred (gcd a b))))
  exact .andI ((congrAp2 remF (.eqRefl _) hg).eqTrans (Prf.andE₁ hab))
    ((congrAp2 remF (.eqRefl _) hg).eqTrans (Prf.andE₂ hab))

/-- `a mod (a + 1) = a`. -/
theorem rem_self_succ (a : PTm n) : Γ ⊢[PRAAx] rem a (succ a) ≐ a :=
  Prf.andE₂ (Division.div_mod_of_lt (.eqRefl (succ a)) (le_refl _))

/-- `gcd(a, b) = 0 → a = 0`. -/
theorem gcd_eq_zero {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ zero) : Γ ⊢[PRAAx] a ≐ zero :=
  (rem_self_succ a).eqSymm.eqTrans (Gcd.divides_inputs (dvd_congr h.eqSymm (dvd_zero a))).andE₁

/-- A zero gcd forces the second input to vanish as well. -/
theorem Gcd.eq_zero_right {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ zero) : Γ ⊢[PRAAx] b ≐ zero :=
  (rem_self_succ b).eqSymm.eqTrans (Gcd.divides_inputs (dvd_congr h.eqSymm (dvd_zero b))).andE₂

/-- A positive second input forces a positive gcd. -/
theorem Gcd.gcd_positive_of_right {a b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b)) := by
  refine .orE (zero_or_succ (gcd a b)) ?_ Prf.hyp0
  exact succ_ne_zero' _ (hb.wk.eqSymm.eqTrans (Gcd.eq_zero_right Prf.hyp0))

/-- `d ∣ x` with `x ≥ 1` gives `d ≤ x`. -/
theorem dvd_le_of_pos {d x : PTm n} (h : Γ ⊢[PRAAx] dvd d x) (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) :
    Γ ⊢[PRAAx] le d x := by
  have e := factor_of_dvd h
  refine .orE (zero_or_succ (quo x d)) ?_ ?_
  · refine succ_ne_zero' _ (a := pred x) (hx.wk.eqSymm.eqTrans (e.wk.eqTrans ?_))
    exact (congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)
  · refine le_of_eq_add (d := d * pred (quo x d)) (e.wk.eqTrans ?_)
    exact (congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_succ _ _) |>.eqTrans (add_comm _ _)

theorem dvd_le {d' x : PTm n} (h : Γ ⊢[PRAAx] dvd (succ d') x) (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) :
    Γ ⊢[PRAAx] le (succ d') x :=
  dvd_le_of_pos h hx

/-- Mutual divisibility implies equality, including when either input is zero. -/
theorem dvd_antisymm {a b : PTm n} (ha : Γ ⊢[PRAAx] dvd a b) (hb : Γ ⊢[PRAAx] dvd b a) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (zero_or_succ a) ?_ (.orE (zero_or_succ b) ?_ ?_)
  · exact Prf.hyp0.eqTrans ((factor_of_dvd ha.wk).eqTrans (mul_eq_zero_of_left Prf.hyp0)).eqSymm
  · exact (factor_of_dvd hb.wk.wk).eqTrans ((mul_eq_zero_of_left Prf.hyp0).eqTrans Prf.hyp0.eqSymm)
  · exact le_antisymm (dvd_le_of_pos ha.wk.wk Prf.hyp0) (dvd_le_of_pos hb.wk.wk Prf.hyp1)

/-- The gcd divides both inputs, including at `gcd(0, 0)`. -/
theorem Gcd.gcd_dvd_all {k : ℕ} {Γ : List (Fm PTm k)} (a b : PTm k) :
    Γ ⊢[PRAAx] dvd (gcd a b) a ⋏ dvd (gcd a b) b := by
  refine .orE (zero_or_succ (gcd a b)) ?_ (gcd_dvd_at Prf.hyp0)
  exact .andI (dvd_congr (gcd_eq_zero Prf.hyp0).eqSymm (rem_zero _))
    (dvd_congr (Gcd.eq_zero_right Prf.hyp0).eqSymm (rem_zero _))

/-- Every common divisor divides the gcd. The zero case follows from `gcd(a, 0) = a`. -/
theorem gcd_greatest_of_dvd {d a b : PTm n} (ha : Γ ⊢[PRAAx] dvd d a) (hb : Γ ⊢[PRAAx] dvd d b) :
    Γ ⊢[PRAAx] dvd d (gcd a b) := by
  refine .orE (zero_or_succ d) ?_ ?_
  · have hd : (d ≐ zero) :: Γ ⊢[PRAAx] d ≐ zero := Prf.hyp0
    have e := (Gcd.congrGcd (.eqRefl a) ((factor_of_dvd hb.wk).eqTrans (mul_eq_zero_of_left hd))).eqTrans
      (Gcd.gcd_zero_right a)
    exact dvd_congr e.eqSymm ha.wk
  · exact dvd_congr_left Prf.hyp0.eqSymm
      (gcd_greatest_at (dvd_congr_left Prf.hyp0 ha.wk) (dvd_congr_left Prf.hyp0 hb.wk))

/-- Swapping the inputs preserves their gcd, including at zero. -/
theorem Gcd.gcd_comm (a b : PTm n) : Γ ⊢[PRAAx] gcd a b ≐ gcd b a :=
  let ab := Gcd.gcd_dvd_all (Γ := Γ) a b
  let ba := Gcd.gcd_dvd_all (Γ := Γ) b a
  dvd_antisymm (gcd_greatest_of_dvd ab.andE₂ ab.andE₁) (gcd_greatest_of_dvd ba.andE₂ ba.andE₁)

/-- If `d` divides `a`, then `gcd(a, d) = d`. -/
theorem Gcd.gcd_of_dvd {a d : PTm n} (h : Γ ⊢[PRAAx] dvd d a) : Γ ⊢[PRAAx] gcd a d ≐ d :=
  dvd_antisymm (Gcd.gcd_dvd_all a d).andE₂ (gcd_greatest_of_dvd h (dvd_refl d))

theorem Gcd.gcd_mul_right (d t : PTm n) : Γ ⊢[PRAAx] gcd (d*t) d ≐ d :=
  Gcd.gcd_of_dvd (dvd_of_multiple (k := t) (.eqRefl _))

theorem Gcd.gcd_zero_left (b : PTm n) : Γ ⊢[PRAAx] gcd zero b ≐ b :=
  (Gcd.gcd_comm zero b).eqTrans (Gcd.gcd_zero_right b)

/-- The gcd respects divisibility of both inputs. -/
theorem Gcd.gcd_dvd_gcd {a b m N : PTm n} (ha : Γ ⊢[PRAAx] dvd a m)
    (hb : Γ ⊢[PRAAx] dvd b N) : Γ ⊢[PRAAx] dvd (gcd a b) (gcd m N) :=
  let parts := Gcd.gcd_dvd_all (Γ := Γ) a b
  gcd_greatest_of_dvd (dvd_trans_all parts.andE₁ ha) (dvd_trans_all parts.andE₂ hb)

/-- Divisors of coprime inputs are coprime, including at zero. -/
theorem Gcd.coprime_divisors {a b m N : PTm n} (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N) :
    Γ ⊢[PRAAx] gcd a b ≐ one :=
  dvd_antisymm (dvd_congr hc (Gcd.gcd_dvd_gcd ha hb)) (dvd_of_multiple (one_mul _).eqSymm)

theorem Gcd.coprime_symm {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] gcd b a ≐ one :=
  (Gcd.gcd_comm b a).eqTrans h

/-- Reducing one argument modulo the other preserves their gcd, including at zero. -/
theorem Gcd.gcd_rem (x d : PTm n) : Γ ⊢[PRAAx] gcd (rem x d) d ≐ gcd x d := by
  have a := Gcd.gcd_dvd_all (Γ := Γ) (rem x d) d
  have b := Gcd.gcd_dvd_all (Γ := Γ) x d
  exact dvd_antisymm
    (gcd_greatest_of_dvd ((rem_rem_of_dvd a.andE₂).eqSymm.eqTrans a.andE₁) a.andE₂)
    (gcd_greatest_of_dvd ((rem_rem_of_dvd b.andE₂).eqTrans b.andE₁) b.andE₂)

theorem Gcd.coprime_of_rem_one {x d : PTm n} (h : Γ ⊢[PRAAx] rem x d ≐ one) :
    Γ ⊢[PRAAx] gcd x d ≐ one :=
  (Gcd.gcd_rem x d).eqSymm.eqTrans ((Gcd.congrGcd h (.eqRefl _)).eqTrans
    ((Gcd.gcd_comm one d).eqTrans (Gcd.gcd_of_dvd (dvd_of_multiple (one_mul d).eqSymm))))

/-- A number one more than a multiple of `M` is coprime to `M`,
including `M = 0` and `M = 1`. -/
theorem Gcd.coprime_of_one_add_mul {g M u : PTm n} (h : Γ ⊢[PRAAx] g ≐ one+M*u) :
    Γ ⊢[PRAAx] gcd g M ≐ one := by
  have d := Gcd.gcd_dvd_all (Γ := Γ) g M
  exact dvd_antisymm (dvd_sub_all (dvd_congr h d.andE₁) (dvd_mul_all u d.andE₂))
    (dvd_of_multiple (one_mul _).eqSymm)

theorem Gcd.zero_not_coprime {b : PTm n} (hb : Γ ⊢[PRAAx] lt one b) :
    Γ ⊢[PRAAx] neg (gcd zero b ≐ one) :=
  .impI (lt_irrefl one _ (lt_congr (.eqRefl one) ((Gcd.gcd_zero_left b).eqSymm.eqTrans Prf.hyp0) hb.wk))

/-- Every common divisor `d = S d'` of `a` and `b` divides `gcd(a, b)`.
Variables `0 = a`, `1 = b`, `2 = d'`. -/
abbrev gcdGreatestFormula : Fm PTm 3 :=
  (dvd (succ (var 2)) (var 0) ⋏ dvd (succ (var 2)) (var 1)) ⟶ dvd (succ (var 2)) (gcd (var 0) (var 1))

theorem gcd_greatest : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 gcdGreatestFormula :=
  closeUniv 3 (.impI (gcd_greatest_at Prf.hyp0.andE₁ Prf.hyp0.andE₂))

/-- If `gcd(a, b) ≥ 1` then it divides `a` and `b`. Variables `0 = a`, `1 = b`. -/
abbrev gcdDividesFormula : Fm PTm 2 :=
  (gcd (var 0) (var 1) ≐ succ (pred (gcd (var 0) (var 1)))) ⟶
    (dvd (gcd (var 0) (var 1)) (var 0) ⋏ dvd (gcd (var 0) (var 1)) (var 1))

theorem gcd_dvd : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 gcdDividesFormula :=
  closeUniv 2 (.impI (gcd_dvd_at Prf.hyp0))

end GcdTheorem

end LeanProofs.IPRA
