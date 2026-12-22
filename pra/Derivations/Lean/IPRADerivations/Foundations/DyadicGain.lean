import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.OrderCertificates

/-!
# Dyadic precision bounds and the ceiling binary logarithm

Packet: `foundations/ipra_continuous_measure_2026-11-20`, `lean/ContinuousMeasure/ActionCompletion.lean`
(host-level Lean there; "This file proves that the explicit arithmetic schedule constructs regular `L1` names"):
`amplitude_reserve` (`(c + 1) 2^{−c} ≤ 1`), `amplitude_absorb` (`c 2^{−c} ≤ 1`) and `gain_at_precision`
("The deliberately simple offset `c` is primitive recursive": a gain `B ≤ c` at precision `p + c + 2` costs at
most `2^{−(p+2)}`), cleared of the dyadic denominators:

* `amplitude_reserve`: `c + 1 ≤ 2^c`; `amplitude_absorb`: `c ≤ 2^c`;
* `gain_at_precision`: `B ≤ c` gives `B 2^{p+2} ≤ 2^{p+c+2}`, i.e. `B 2^{−(p+c+2)} ≤ 2^{−(p+2)}`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DyadicGain

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary (succ_le_two_pow)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (ex_intro ex_elim ex_least one_ne_zero zero_of_compl_ne ne_of_compl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem amplitude_reserve (c : PTm n) : Γ ⊢[PRAAx] le (succ c) (pw two c) := succ_le_two_pow c

theorem amplitude_absorb (c : PTm n) : Γ ⊢[PRAAx] le c (pw two c) :=
  le_trans (le_succ_self c) (amplitude_reserve c)

/-- `B ≤ c` gives `B 2^{p+2} ≤ 2^{p+c+2}`. -/
theorem gain_at_precision {B c : PTm n} (p : PTm n) (hB : Γ ⊢[PRAAx] le B c) :
    Γ ⊢[PRAAx] le (B * pw two (p + num 2)) (pw two (p + c + num 2)) := by
  have ha := amplitude_absorb (Γ := Γ) c
  have e := natEq ((congrAp2 (Γ := Γ) powF (show Γ ⊢[PRAAx] p + c + num 2 ≐ (p + num 2) + c by
    ipra_ring) (.eqRefl two)).eqTrans (pw_add _ _ _))
  ipra_le 𝔟 (pw two (p + num 2)) * (sl hB + sl ha) with e

/-! ## Ceiling binary logarithms

Search for the first exponent `j` with `x ≤ 2^j`. The ordinary ceiling
search checks exponents through `x`, including `0` when `x = 0`. A tighter
upper bound `B` permits the shorter program `boundedClog x B`. -/

/-- `[x ≤ 2^j]` over `0 = j`, `1 = x`. -/
abbrev fitB : PTm 2 := monus one (monus (var 1) (pw two (var 0)))

/-- Search for the ceiling binary logarithm only through a supplied exponent `B`.
For `x ≤ 2^B` this returns the least exponent covering `x`. -/
abbrev boundedClog (x B : PTm n) : PTm n := LeanProofs.IPRA.Foundations.BoundedReflection.wit fitB (succ B) x

/-- `λ(x)`: the least `j ≤ x` with `x ≤ 2^j`. -/
abbrev clog (x : PTm n) : PTm n := LeanProofs.IPRA.Foundations.BoundedReflection.wit fitB (succ x) x

theorem inst2_fitB (j x : PTm n) : inst2 fitB j x = monus one (monus x (pw two j)) := by simp [inst2]

def ltPowInv (x : PTm n) : Fm PTm n := le x (pw two x)

ipra_subst ltPowInv

/-- `x ≤ 2^x`. -/
theorem le_pow_self (x : PTm n) : Γ ⊢[PRAAx] le x (pw two x) :=
  amplitude_absorb x

/-- A certified upper bound on the exponent also bounds the search. -/
theorem bounded_clog_spec (x B : PTm n) (h : Γ ⊢[PRAAx] le x (pw two B)) :
    Γ ⊢[PRAAx] le x (pw two (boundedClog x B)) ⋏ le (boundedClog x B) B := by
  have hfit : Γ ⊢[PRAAx] neg (inst2 fitB B x ≐ zero) := by
    rw [inst2_fitB]
    exact .impI (one_ne_zero _ ((Common.monus_one_of_zero h.wk).eqSymm.eqTrans Prf.hyp0))
  have el := ex_elim fitB (ex_intro fitB hfit (le_refl (succ B)))
  have hne := el.andE₂
  rw [inst2_fitB] at hne
  exact .andI (zero_of_compl_ne hne) (Order.le_of_lt_succ el.andE₁)

/-- Every smaller exponent fails the test, even if `B` is insufficient. -/
theorem bounded_clog_least {j x B : PTm n} (hj : Γ ⊢[PRAAx] lt j (boundedClog x B)) :
    Γ ⊢[PRAAx] lt (pw two j) x := by
  have z := ex_least fitB hj
  rw [inst2_fitB] at z
  exact .orE (lt_or_le (pw two j) x) Prf.hyp0 (.botE _ ((ne_of_compl z).wk.impE Prf.hyp0))

/-- `x ≤ 2^{λ(x)}` and `λ(x) ≤ x`. -/
theorem clog_spec (x : PTm n) : Γ ⊢[PRAAx] le x (pw two (clog x)) ⋏ le (clog x) x :=
  bounded_clog_spec x x (le_pow_self x)

/-- `j < λ(x)` gives `2^j < x`. -/
theorem clog_least {j x : PTm n} (hj : Γ ⊢[PRAAx] lt j (clog x)) : Γ ⊢[PRAAx] lt (pw two j) x :=
  bounded_clog_least (B := x) hj

/-- An exponent with `2^j < x` is strictly below the ceiling. -/
theorem lt_clog_of_pw_lt {j x : PTm n} (h : Γ ⊢[PRAAx] lt (pw two j) x) :
    Γ ⊢[PRAAx] lt j (clog x) :=
  .orE (lt_or_le j (clog x)) Prf.hyp0
    (le_lt_absurd _ (le_trans (clog_spec x).andE₁ (pw_le_pw_exp Common.one_le_two Prf.hyp0)) h.wk)

/-- Any exponent covering `x` is at least its ceiling binary logarithm. -/
theorem clog_le_of_le_pw {x B : PTm n} (h : Γ ⊢[PRAAx] le x (pw two B)) :
    Γ ⊢[PRAAx] le (clog x) B :=
  .orE (lt_or_le B (clog x)) (le_lt_absurd _ h.wk (clog_least Prf.hyp0)) Prf.hyp0

/-- The two search programs give the same answer
whenever the supplied endpoint covers `x`. -/
theorem bounded_clog_eq {x B : PTm n} (h : Γ ⊢[PRAAx] le x (pw two B)) :
    Γ ⊢[PRAAx] boundedClog x B ≐ clog x :=
  le_antisymm
    (.orE (lt_or_le (clog x) (boundedClog x B))
      (le_lt_absurd _ (clog_spec x).andE₁ (bounded_clog_least (B := B) Prf.hyp0)) Prf.hyp0)
    (clog_le_of_le_pw (bounded_clog_spec x B h).andE₁)

/-- `2^s ≤ m` gives `s ≤ λ(m)`. -/
theorem clog_ge {s m : PTm n} (h : Γ ⊢[PRAAx] le (pw two s) m) : Γ ⊢[PRAAx] le s (clog m) := by
  have step : Γ ⊢[PRAAx] lt (pw two (clog m)) (pw two (succ (clog m))) :=
    lt_congr (Common.mul_one_right _) (pw_succ two _).eqSymm
      (Order.mul_lt_mul_left (a := one) (b := two) (pw_one_le Common.one_le_two _) (le_refl two))
  exact .orE (lt_or_le (clog m) s)
    (le_lt_absurd _ (le_trans h.wk (clog_spec m).andE₁)
      (lt_of_lt_of_le step.wk (pw_le_pw_exp Common.one_le_two Prf.hyp0))) Prf.hyp0

/-- `λ(x) ≥ 1` for `x ≥ 2`. -/
theorem clog_pos {x : PTm n} (h : Γ ⊢[PRAAx] le two x) : Γ ⊢[PRAAx] le one (clog x) :=
  clog_ge (le_congr (pw_one two).eqSymm (.eqRefl _) h)

/-- The predecessor of the ceiling logarithm. -/
abbrev ell (x : PTm n) : PTm n := pred (clog x)

/-- `2^(λ−1) < x ≤ 2^λ` when `x ≥ 2`. -/
theorem clog_bracket {x : PTm n} (h : Γ ⊢[PRAAx] le two x) :
    Γ ⊢[PRAAx] lt (pw two (ell x)) x ⋏ le x (pw two (succ (ell x))) := by
  have hp := Common.pos_of_one_le (clog_pos h)
  exact .andI (clog_least (Common.pred_lt hp))
    (le_congr (.eqRefl _) (congrAp2 powF hp (.eqRefl two)) (clog_spec x).andE₁)

/-- At `x + 1` the strict endpoint changes sides, giving the floor logarithm of `x`. -/
theorem clog_succ_bracket {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw two (ell (succ x))) x ⋏ lt x (pw two (succ (ell (succ x)))) := by
  have br := clog_bracket (x := succ x) (Common.succ_le_succ hx)
  exact .andI (Common.le_of_lt_succ br.andE₁) br.andE₂

/-- A positive input retains every lower dyadic threshold at its floor logarithm. -/
theorem le_ell_succ_of_pw_le {x e : PTm n} (hx : Γ ⊢[PRAAx] le one x)
    (h : Γ ⊢[PRAAx] le (pw two e) x) : Γ ⊢[PRAAx] le e (ell (succ x)) := by
  have hp := Common.pos_of_one_le (clog_pos (x := succ x) (Common.succ_le_succ hx))
  exact Common.le_of_lt_succ (lt_congr (.eqRefl e) hp (lt_clog_of_pw_lt (Common.lt_succ_of_le h)))

#print axioms bounded_clog_eq
#print axioms clog_bracket

end LeanProofs.IPRA.Foundations.DyadicGain

export_ipra Foundations.DyadicGain (clog clog_spec le_pow_self)
