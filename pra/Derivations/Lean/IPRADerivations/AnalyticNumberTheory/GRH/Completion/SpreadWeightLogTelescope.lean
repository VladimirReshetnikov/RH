import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadWeightLogEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound

/-!
# The lower bound of the harmonic logarithm in the base `3`

Write `S(K, F) = ∑_{1 ≤ j ≤ K} ⌊F / j⌋` (`Harmonic.S`) and `F = H!`. For `j ≤ H` the quotient
`F / j` is exact. This module proves, for arbitrary terms in an arbitrary context:

* `term_bound`: for `1 ≤ j ≤ H`, `(j + 1) ^ F ≤ 3 ^ (F / j) · j ^ F`.
* `telescope`: for `M + d ≤ H`,
  `(M + d + 1) ^ F · 3 ^ S(M, F) ≤ 3 ^ S(M + d, F) · (M + 1) ^ F`.
* `base_three_lower_range`: for `M ≤ K ≤ H`,
  `(K + 1) ^ F ≤ 3 ^ (S(K, F) ∸ S(M, F)) · (M + 1) ^ F`, that is
  `(K + 1) / (M + 1) ≤ 3 ^ (∑_{M < j ≤ K} 1/j)`.
* `base_three_lower_weight`: for `1 ≤ b` and `M · b ≤ H`,
  `SpreadDecayLogBridge.baseThreeLower (M · b + 1) (M + 1) (logNum M F b) F`: the harmonic logarithm
  `L = logNum M F b / F` of `b` at the mesh `M` satisfies `(M b + 1) / (M + 1) ≤ 3 ^ L`.

Proof. `term_bound` is `SpreadWeightLogEuler.succ_pw_multiple` with `F = j · (F / j)`
(`dvd_fact`). `telescope` is a quantifier-free induction on `d` with `M`, `H` fixed; the guard
`M + d ≤ H` is part of the formula. The step multiplies the left side by
`((j + 1) / j) ^ F` and the right side by `3 ^ (F / j)`, with `j = M + d + 1`. For the range, write
`K = M + (K ∸ M)` and cancel `3 ^ S(M, F)`.

No rounding occurs: the floors in `S` are exact for the denominators `j ≤ H`. The mesh `M` may be
zero.

Not proved here: nothing is assumed; all statements are derived for arbitrary terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogTelescope

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S S_at_succ hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open SpreadDecayLogCore (one_le_three)
open SpreadDecayLogBridge (baseThreeLower)
open SpreadWeightLogEuler (succ_pw_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One term -/

/-- For `j = d' + 1 ≤ H`: `(j + 1) ^ (H!) ≤ 3 ^ (H! / j) · j ^ (H!)`. -/
theorem term_bound (d' H : PTm n) (h : Γ ⊢[PRAAx] le (succ d') H) :
    Γ ⊢[PRAAx] le (pw (succ (succ d')) (fact H))
      (pw (num 3) (quo (fact H) (succ d')) * pw (succ d') (fact H)) :=
  succ_pw_multiple (succ d') (quo (fact H) (succ d')) (fact H) (Common.one_le_succ d')
    (eq_of_dvd' (Common.succ_pos d') (dvd_fact h))

/-! ### The telescoping induction -/

theorem telescope_base (M F : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (M + zero)) F * pw (num 3) (S M F))
      (pw (num 3) (S (M + zero) F) * pw (succ M) F) := by
  have e : Γ ⊢[PRAAx] M ≐ M + zero := (add_zero M).eqSymm
  exact le_congr
    (congrMul (congrAp2 powF (.eqRefl F) (congrSucc e)) (.eqRefl (pw (num 3) (S M F))))
    ((mul_comm (pw (succ M) F) (pw (num 3) (S M F))).eqTrans
      (congrMul (congrAp2 powF (congrAp2 (sumF hB) e (.eqRefl F)) (.eqRefl (num 3)))
        (.eqRefl (pw (succ M) F))))
    (le_refl (pw (succ M) F * pw (num 3) (S M F)))

theorem telescope_step {M d H : PTm n} (hH : Γ ⊢[PRAAx] le (M + succ d) H)
    (ih : Γ ⊢[PRAAx] le (pw (succ (M + d)) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S (M + d) (fact H)) * pw (succ M) (fact H))) :
    Γ ⊢[PRAAx] le (pw (succ (M + succ d)) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S (M + succ d) (fact H)) * pw (succ M) (fact H)) := by
  have eJ : Γ ⊢[PRAAx] M + succ d ≐ succ (M + d) := add_succ M d
  have hj : Γ ⊢[PRAAx] le (succ (M + d)) H := le_congr eJ (.eqRefl H) hH
  have key : Γ ⊢[PRAAx] le (pw (succ (succ (M + d))) (fact H))
      (pw (num 3) (quo (fact H) (succ (M + d))) * pw (succ (M + d)) (fact H)) :=
    term_bound (M + d) H hj
  have e3 : Γ ⊢[PRAAx] pw (num 3) (S (succ (M + d)) (fact H)) ≐
      pw (num 3) (S (M + d) (fact H)) * pw (num 3) (quo (fact H) (succ (M + d))) :=
    (congrAp2 powF (S_at_succ (M + d) (fact H)) (.eqRefl (num 3))).eqTrans
      (pw_add (num 3) (S (M + d) (fact H)) (quo (fact H) (succ (M + d))))
  have core : Γ ⊢[PRAAx] le (pw (succ (succ (M + d))) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S (succ (M + d)) (fact H)) * pw (succ M) (fact H)) := by
    ipra_le 𝔞 (pw (num 3) (S M (fact H))) * sl key +
      𝔞 (pw (num 3) (quo (fact H) (succ (M + d)))) * sl ih with
      𝔞 (pw (succ M) (fact H)) * natEq e3
  exact le_congr
    (congrMul (congrAp2 powF (.eqRefl (fact H)) (congrSucc eJ.eqSymm))
      (.eqRefl (pw (num 3) (S M (fact H)))))
    (congrMul (congrAp2 powF (congrAp2 (sumF hB) eJ.eqSymm (.eqRefl (fact H))) (.eqRefl (num 3)))
      (.eqRefl (pw (succ M) (fact H)))) core

/-- Variables: `0 = d` (induction), `1 = M`, `2 = H`. -/
private abbrev telescopeF : Fm PTm 3 :=
  le (var 1 + var 0) (var 2) ⟶
    le (pw (succ (var 1 + var 0)) (fact (var 2)) * pw (num 3) (S (var 1) (fact (var 2))))
      (pw (num 3) (S (var 1 + var 0) (fact (var 2))) * pw (succ (var 1)) (fact (var 2)))

private theorem telescope₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] telescopeF := by
  ipra_ind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_ap2]
  · exact .impI (telescope_base _ _)
  · refine .impI ?_
    exact telescope_step Prf.hyp0
      (.impE Prf.hyp1
        (le_trans (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0))

/-- **The telescoping product.** For `M + d ≤ H` and `F = H!`,
`(M + d + 1) ^ F · 3 ^ S(M, F) ≤ 3 ^ S(M + d, F) · (M + 1) ^ F`. -/
theorem telescope (M d H : PTm n) (h : Γ ⊢[PRAAx] le (M + d) H) :
    Γ ⊢[PRAAx] le (pw (succ (M + d)) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S (M + d) (fact H)) * pw (succ M) (fact H)) := by
  have i := inst (Γ := Γ) telescope₀ (![d, M, H] : Fin 3 → PTm n)
  simp [PTm.subst_num] at i
  exact .impE i h

/-! ### The lower bound of the harmonic logarithm -/

/-- **The harmonic sum over `M < j ≤ K` in the base `3`.** For `M ≤ K ≤ H` and `F = H!`,
`(K + 1) ^ F ≤ 3 ^ (S(K, F) ∸ S(M, F)) · (M + 1) ^ F`. -/
theorem base_three_lower_range (M K H : PTm n)
    (hMK : Γ ⊢[PRAAx] le M K) (hK : Γ ⊢[PRAAx] le K H) :
    Γ ⊢[PRAAx] baseThreeLower (succ K) (succ M) (monus (S K (fact H)) (S M (fact H)))
      (fact H) := by
  have e : Γ ⊢[PRAAx] K ≐ M + monus K M := eq_add_of_le hMK
  have t : Γ ⊢[PRAAx] le (pw (succ (M + monus K M)) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S (M + monus K M) (fact H)) * pw (succ M) (fact H)) :=
    telescope M (monus K M) H (le_congr e (.eqRefl H) hK)
  have atK : Γ ⊢[PRAAx] le (pw (succ K) (fact H) * pw (num 3) (S M (fact H)))
      (pw (num 3) (S K (fact H)) * pw (succ M) (fact H)) :=
    le_congr
      (congrMul (congrAp2 powF (.eqRefl (fact H)) (congrSucc e.eqSymm))
        (.eqRefl (pw (num 3) (S M (fact H)))))
      (congrMul (congrAp2 powF (congrAp2 (sumF hB) e.eqSymm (.eqRefl (fact H))) (.eqRefl (num 3)))
        (.eqRefl (pw (succ M) (fact H)))) t
  have eS : Γ ⊢[PRAAx] S K (fact H) ≐ S M (fact H) + monus (S K (fact H)) (S M (fact H)) :=
    eq_add_of_le (S_mono (fact H) hMK)
  have e3 : Γ ⊢[PRAAx] pw (num 3) (S K (fact H)) ≐
      pw (num 3) (S M (fact H)) * pw (num 3) (monus (S K (fact H)) (S M (fact H))) :=
    (congrAp2 powF eS (.eqRefl (num 3))).eqTrans
      (pw_add (num 3) (S M (fact H)) (monus (S K (fact H)) (S M (fact H))))
  have scaled : Γ ⊢[PRAAx] le (pw (num 3) (S M (fact H)) * pw (succ K) (fact H))
      (pw (num 3) (S M (fact H)) *
        (pw (num 3) (monus (S K (fact H)) (S M (fact H))) * pw (succ M) (fact H))) := by
    ipra_le sl atK with - 𝔞 (pw (succ M) (fact H)) * natEq e3
  unfold baseThreeLower
  exact Common.mul_cancel_le (pw_one_le one_le_three (S M (fact H))) scaled

/-- **The harmonic logarithm of `b` at the mesh `M` in the base `3`.** For `1 ≤ b`, `M · b ≤ H`
and `F = H!`: `(M b + 1) ^ F ≤ 3 ^ (logNum M F b) · (M + 1) ^ F`. -/
theorem base_three_lower_weight (M b H : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hH : Γ ⊢[PRAAx] le (M * b) H) :
    Γ ⊢[PRAAx] baseThreeLower (succ (M * b)) (succ M) (logNum M (fact H) b) (fact H) := by
  have hMK : Γ ⊢[PRAAx] le M (M * b) :=
    le_congr (Common.mul_one_right M) (.eqRefl (M * b)) (mul_le_mul_left M hb)
  exact base_three_lower_range M (M * b) H hMK hH

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogTelescope
