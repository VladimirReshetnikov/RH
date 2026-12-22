import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.BinderTactics

/-!
# Divisors of a coprime product (`robin_ipra_research_2026-11-19`, multiplicativity of `σ`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/lcm_bridge.tex`, Lemma "Exact finite identity":
"The finite geometric-series formula and multiplicativity of `σ` give `A(L_P) = Π_{p≤P} (1 − p^{−a_p(P)−1})/(1 − p^{−1})`",
and `report.tex`, `thm:three` (products of at most three prime powers). Multiplicativity of `σ` rests on the
factorization of the divisors of a coprime product, proved here for `m, N ≥ 1` with `gcd(m, N) = 1`:

* `split_of_dvd` factors each positive divisor `d` of `mN` as `a b` with
  `a = gcd(d, m) ∣ m` and `b = d / a ∣ N`. Only uniqueness needs coprimality.
* `split_unique`: `a b = a' b'` with `a, a' ∣ m`, `b, b' ∣ N` forces `a = a'` and `b = b'`;
* `cnt_pt`: the pointwise count `[a ∣ m][b ∣ N][ab = d] = [d ∣ mN][a = a₀][b = b₀]` for `d ≥ 1`, with
  `a₀ = gcd(d, m)`, `b₀ = d / a₀`: each divisor of `mN` has exactly one factorization, and other `d` have none.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Cancellation and positivity -/

alias mul_cancel := LeanProofs.IPRA.Common.mul_cancel_eq

/-- A divisor of a positive number is positive. -/
theorem pos_of_dvd {a m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] dvd a m) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  pos_of_eq_mul hm ((factor_of_dvd h).eqTrans (mul_comm _ _))

/-! ## Existence and uniqueness of the factorization -/

/-- A divisor `d ≥ 1` of `mN` is `gcd(d, m) · (d / gcd(d, m))` with the factors dividing `m` and `N`. -/
theorem split_of_dvd {d m N : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (h : Γ ⊢[PRAAx] dvd d (m * N)) :
    (Γ ⊢[PRAAx] dvd (gcd d m) m) ∧ (Γ ⊢[PRAAx] dvd (quo d (gcd d m)) N) ∧
      (Γ ⊢[PRAAx] d ≐ gcd d m * quo d (gcd d m)) := by
  have parts := Gcd.gcd_dvd_all (Γ := Γ) d m
  have eq := factor_of_dvd parts.andE₁
  have pos := gcd_pos (B := m) hd
  have div : Γ ⊢[PRAAx] dvd d (N * gcd d m) :=
    Gcd.dvd_mul_gcd (dvd_of_multiple (mul_comm N d)) (dvd_congr (mul_comm m N) h)
  refine ⟨parts.andE₂, dvd_of_multiple (k := quo (N * gcd d m) d) (mul_cancel pos ?_), eq⟩
  exact (mul_comm _ _).eqTrans ((factor_of_dvd div).eqTrans
    ((congrMul eq (.eqRefl _)).eqTrans (mul_assoc _ _ _)))

theorem split_exists {d m N : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_hc : Γ ⊢[PRAAx] gcd m N ≐ one)
    (h : Γ ⊢[PRAAx] dvd d (m * N)) :
    (Γ ⊢[PRAAx] dvd (gcd d m) m) ∧ (Γ ⊢[PRAAx] dvd (quo d (gcd d m)) N) ∧
      (Γ ⊢[PRAAx] d ≐ gcd d m * quo d (gcd d m)) :=
  split_of_dvd hd h

/-- Divisors of coprime inputs are coprime, including at zero. -/
theorem coprime_divisors {a b m N : PTm n} (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N) :
    Γ ⊢[PRAAx] gcd a b ≐ one :=
  let parts := Gcd.gcd_dvd_all (Γ := Γ) a b
  dvd_antisymm (dvd_congr hc (gcd_greatest_of_dvd (dvd_trans_all parts.andE₁ ha)
    (dvd_trans_all parts.andE₂ hb))) (dvd_of_multiple (one_mul _).eqSymm)

private theorem left_factor_dvd {a b a' b' m N : PTm n}
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one) (ha : Γ ⊢[PRAAx] dvd a m)
    (hb' : Γ ⊢[PRAAx] dvd b' N) (h : Γ ⊢[PRAAx] a * b ≐ a' * b') :
    Γ ⊢[PRAAx] dvd a a' :=
  Gcd.gauss (coprime_divisors hc ha hb') (dvd_of_multiple ((mul_comm _ _).eqTrans h.eqSymm))

/-- `a b = a' b'` with `a, a' ∣ m`, `b, b' ∣ N` and `gcd(m, N) = 1` forces `a = a'`, `b = b'`. -/
theorem split_unique {a b a' b' m N : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (_hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one) (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N)
    (ha' : Γ ⊢[PRAAx] dvd a' m) (hb' : Γ ⊢[PRAAx] dvd b' N) (h : Γ ⊢[PRAAx] a * b ≐ a' * b') :
    (Γ ⊢[PRAAx] a ≐ a') ∧ (Γ ⊢[PRAAx] b ≐ b') :=
  let e := dvd_antisymm (left_factor_dvd hc ha hb' h) (left_factor_dvd hc ha' hb h.eqSymm)
  ⟨e, mul_cancel (pos_of_dvd hm ha) (h.eqTrans (congrMul e.eqSymm (.eqRefl _)))⟩

/-! ## The pointwise count -/

/-- Three indicators: either their product vanishes or all three are `1`. -/
theorem tri {x y z : PTm n} (hx : Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ one)) (hy : Γ ⊢[PRAAx] (y ≐ zero) ⋎ (y ≐ one))
    (hz : Γ ⊢[PRAAx] (z ≐ zero) ⋎ (z ≐ one)) :
    Γ ⊢[PRAAx] (x * y * z ≐ zero) ⋎ ((x ≐ one) ⋏ ((y ≐ one) ⋏ (z ≐ one))) :=
  .orE hx (.orI₁ (mul_eq_zero_of_left (mul_eq_zero_of_left Prf.hyp0)))
    (.orE hy.wk (.orI₁ (mul_eq_zero_of_left (mul_eq_zero_of_right Prf.hyp0)))
      (.orE hz.wk.wk (.orI₁ (mul_eq_zero_of_right Prf.hyp0)) (.orI₂ (.andI Prf.hyp1.wk (.andI Prf.hyp1 Prf.hyp0)))))

/-- All three tests pass for `(a, b)`: `d ∣ mN`. -/
theorem pass_dvd {d m N a b : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (_hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N)
    (hab : Γ ⊢[PRAAx] a * b ≐ d) : Γ ⊢[PRAAx] dvd d (m * N) :=
  dvd_congr_left hab (dvd_mul_pair ha hb)

private abbrev all_one (a b c : PTm n) : Fm PTm n :=
  (a ≐ one) ⋏ ((b ≐ one) ⋏ (c ≐ one))

private theorem product_one {a b c : PTm n} (h : Γ ⊢[PRAAx] all_one a b c) :
    Γ ⊢[PRAAx] a * b * c ≐ one :=
  (congrMul ((congrMul h.andE₁ h.andE₂.andE₁).eqTrans (one_mul _)) h.andE₂.andE₂).eqTrans (one_mul _)

/-- Products of three indicators agree when the passing tests are equivalent. -/
private theorem tri_congr {a b c x y z : PTm n}
    (lhs : Γ ⊢[PRAAx] (a * b * c ≐ zero) ⋎ all_one a b c)
    (rhs : Γ ⊢[PRAAx] (x * y * z ≐ zero) ⋎ all_one x y z)
    (forward : Γ ⊢[PRAAx] all_one a b c ⟶ all_one x y z)
    (backward : Γ ⊢[PRAAx] all_one x y z ⟶ all_one a b c) :
    Γ ⊢[PRAAx] a * b * c ≐ x * y * z :=
  .orE lhs
    (.orE rhs.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm)
      (succ_ne_zero' _ ((product_one (.impE backward.wk.wk Prf.hyp0)).eqSymm.eqTrans Prf.hyp1)))
    ((product_one Prf.hyp0).eqTrans (product_one (.impE forward.wk Prf.hyp0)).eqSymm)

/-- `[a ∣ m][b ∣ N][ab = d] = [d ∣ mN][a = gcd(d,m)][b = d/gcd(d,m)]` for `d, m, N ≥ 1`, `gcd(m, N) = 1`. -/
theorem cnt_pt {d m N : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hc : Γ ⊢[PRAAx] gcd m N ≐ one) (a b : PTm n) :
    Γ ⊢[PRAAx] eqb (rem m a) zero * eqb (rem N b) zero * eqb (a * b) d ≐
      eqb (rem (m * N) d) zero * (eqb a (gcd d m) * eqb b (quo d (gcd d m))) := by
  let lhs := all_one (eqb (rem m a) zero) (eqb (rem N b) zero) (eqb (a * b) d)
  let rhs := all_one (eqb (rem (m * N) d) zero) (eqb a (gcd d m)) (eqb b (quo d (gcd d m)))
  have forward : Γ ⊢[PRAAx] lhs ⟶ rhs := by
    ipra_enter [h]
    have ha := eq_of_eqb h.andE₁; have hb := eq_of_eqb h.andE₂.andE₁; have hab := eq_of_eqb h.andE₂.andE₂
    have divisor := pass_dvd hd.wk hm.wk hN.wk ha hb hab
    obtain ⟨ha₀, hb₀, split⟩ := split_of_dvd hd.wk divisor
    obtain ⟨ea, eb⟩ := split_unique hm.wk hN.wk hc.wk ha hb ha₀ hb₀ (hab.eqTrans split)
    exact .andI (eqb_of_eq divisor) (.andI (eqb_of_eq ea) (eqb_of_eq eb))
  have backward : Γ ⊢[PRAAx] rhs ⟶ lhs := by
    ipra_enter [h]
    obtain ⟨ha₀, hb₀, split⟩ := split_of_dvd hd.wk (eq_of_eqb h.andE₁)
    have ea := eq_of_eqb h.andE₂.andE₁; have eb := eq_of_eqb h.andE₂.andE₂
    exact .andI (eqb_of_eq (dvd_congr_left ea.eqSymm ha₀)) (.andI
      (eqb_of_eq (dvd_congr_left eb.eqSymm hb₀)) (eqb_of_eq ((congrMul ea eb).eqTrans split.eqSymm)))
  exact (tri_congr (tri (eqb_cases _ _) (eqb_cases _ _) (eqb_cases _ _))
    (tri (eqb_cases _ _) (eqb_cases _ _) (eqb_cases _ _)) forward backward).eqTrans (mul_assoc _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit

export_ipra AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
