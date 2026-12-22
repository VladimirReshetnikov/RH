import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiDouble

/-!
# `φ(n M) = M φ(n)` when `M ∣ nᵗ`, and the power identity

Packet: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Theorem `thm:phi-power`:
`φ(n^k) = n^{k−1} φ(n)` for `n, k ≥ 1`.

No factorization is needed:

* `pow_point` follows by passing coprimality from `n` to `nᵗ` and then to its positive divisor `M`.
* `coprime_bit_power` identifies the unit indicators for `n` and `nᵏ` whenever `k ≥ 1`, even if `n = 0`.
* `per_sum`: `[gcd(k, n) = 1]` has period `n` (`PhiDouble.gcd_period`), so
  `∑_{k<nM} [gcd(k, n) = 1] = M φ(n)` by induction on `M` with `PhiDouble.sum_split`;
* `phi_mul_pow`: `M ∣ nᵗ → φ(nM) = M φ(n)`; with `M = n^{k−1}` this is `phi_power`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PhiPower

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (eqb_iff shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (shift_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiDouble (shiftBy inst2_shiftBy gcd_period)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Periodic sums -/

theorem per_step {N M : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (ih : Γ ⊢[PRAAx] ap2 (sumF totBody) (N * M) N ≐ M * phi N) :
    Γ ⊢[PRAAx] ap2 (sumF totBody) (N * succ M) N ≐ succ M * phi N := by
  have e : Γ ⊢[PRAAx] N * succ M ≐ N + N * M := (mul_succ _ _).eqTrans (add_comm _ _)
  have s₄ : Γ ⊢[PRAAx] ap2 (sumF (shiftBy totBody)) (N * M) N ≐ ap2 (sumF totBody) (N * M) N := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [inst2_shiftBy, inst2_tot, inst2_tot]
    exact congrEqb (gcd_period (shift_pos hN).wk _) (.eqRefl _)
  refine (congrAp2 (sumF totBody) e (.eqRefl _)).eqTrans ((PhiDouble.sum_split totBody (N * M) N).eqTrans ?_)
  refine (congrAdd (.eqRefl _) (s₄.eqTrans ih)).eqTrans ?_
  exact (add_comm _ _).eqTrans (succ_mul _ _).eqSymm

/-- `∑_{k<nM} [gcd(k, n) = 1] = M φ(n)`. -/
theorem per_sum {N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (M : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF totBody) (N * M) N ≐ M * phi N := by
  ipra_qfind_at M with
    (ap2 (sumF totBody) (Syn.shift N * var 0) (Syn.shift N) ≐ var 0 * phi (Syn.shift N))
    only [Fm.subst_eq, PTm.subst_mul, subst_ap2]
  · exact (congrAp2 (sumF totBody) (mul_zero _) (.eqRefl _)).eqTrans
      ((sum_zero _ _).eqTrans (zero_mul _).eqSymm)
  · exact per_step (shift_pos hN).wk Prf.hyp0

/-! ## The pointwise identity -/

section Point

variable {N M t : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
  (hd : Γ ⊢[PRAAx] dvd M (pw N t))
include hN hM hd

omit hN in
/-- `gcd(k, n) = 1 → gcd(k, M) = 1` when `M ∣ nᵗ`. -/
theorem cop_of_pow {k : PTm n} (h : Γ ⊢[PRAAx] gcd k N ≐ one) : Γ ⊢[PRAAx] gcd k M ≐ one :=
  coprime_dvd_right hM hd (coprime_pow_right h t)

/-- `[gcd(k, nM) = 1] = [gcd(k, n) = 1]` when `M ∣ nᵗ`. -/
theorem pow_point (k : PTm n) : Γ ⊢[PRAAx] eqb (gcd k (N * M)) one ≐ eqb (gcd k N) one :=
  eqb_iff (.impI (cop_left hN.wk Prf.hyp0))
    (.impI (coprime_mul_right Prf.hyp0 (cop_of_pow hM.wk hd.wk Prf.hyp0)))

/-- `φ(nM) = M φ(n)` when `M ∣ nᵗ`. -/
theorem phi_mul_pow_at : Γ ⊢[PRAAx] phi (N * M) ≐ M * phi N := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift M) (pw (Syn.shift N) (Syn.shift t)) := by
    simpa only [Syn.shift, subst_ap2] using Gcd.shift_dvd hd
  refine (sum_congr_bounded totBody totBody (N * M) N (N * M) (.allI (.impI ?_))).eqTrans (per_sum hN M)
  rw [inst2_tot, inst2_tot, shift_mul']
  exact pow_point (shift_pos hN).wk (shift_pos hM).wk hd'.wk _

end Point

/-- Raising the modulus to a positive power preserves the unit bit.
Neither the residue nor the base has to be positive. -/
theorem coprime_bit_power (x M k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] eqb (gcd x (pw M k)) one ≐ eqb (gcd x M) one := by
  have e : Γ ⊢[PRAAx] pw M k ≐ pw M (pred k) * M :=
    (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl M)).eqTrans (pw_succ _ _)
  refine eqb_iff (.impI ?_) (.impI (coprime_pow_right Prf.hyp0 k))
  exact Gcd.coprime_symm (coprime_factor_right
    ((Gcd.congrGcd e.eqSymm.wk (.eqRefl x)).eqTrans (Gcd.coprime_symm Prf.hyp0)))

/-- A power and the square of the same base have identical unit indicators. -/
theorem coprime_bit_power_square (x M k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] eqb (gcd x (pw M k)) one ≐ eqb (gcd x (M * M)) one :=
  (coprime_bit_power x M k hk).eqTrans ((coprime_bit_power x M two Common.one_le_two).eqSymm.eqTrans
    (congrEqb (Gcd.congrGcd (.eqRefl x) (Common.pw_two M)) (.eqRefl one)))

/-- Compute the totient of a square by counting only through the base. -/
theorem phi_square {M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] phi (M * M) ≐ M * phi M :=
  phi_mul_pow_at hM hM (t := one) (dvd_congr (pw_one M).eqSymm (dvd_self' hM))

/-- `thm:phi-power` at arbitrary terms: `φ(n^{k+1}) = n^k φ(n)` for `n ≥ 1`. -/
theorem phi_power_at {N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (k : PTm n) :
    Γ ⊢[PRAAx] phi (pw N (succ k)) ≐ pw N k * phi N := by
  have e : Γ ⊢[PRAAx] pw N (succ k) ≐ N * pw N k := (pw_succ _ _).eqTrans (mul_comm _ _)
  have hp := Common.pos_pw hN k
  exact (congrAp2 (sumF totBody) e e).eqTrans (phi_mul_pow_at hN hp (t := k) (dvd_self' hp))

/-- `M ∣ nᵗ → φ(nM) = M φ(n)`; variables `0 = n − 1`, `1 = M − 1`, `2 = t`. -/
abbrev phiMulPowFormula : Fm PTm 3 :=
  dvd (succ (var 1)) (pw (succ (var 0)) (var 2)) ⟶
    phi (succ (var 0) * succ (var 1)) ≐ succ (var 1) * phi (succ (var 0))

theorem phi_mul_pow : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 phiMulPowFormula :=
  closeUniv 3 (.impI (phi_mul_pow_at (Common.succ_pos _) (Common.succ_pos _) Prf.hyp0))

/-- `thm:phi-power`: `φ(n^{k+1}) = n^k φ(n)`; variables `0 = n − 1`, `1 = k`. -/
abbrev phiPowerFormula : Fm PTm 2 :=
  phi (pw (succ (var 0)) (succ (var 1))) ≐ pw (succ (var 0)) (var 1) * phi (succ (var 0))

theorem phi_power : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 phiPowerFormula :=
  closeUniv 2 (phi_power_at (Common.succ_pos _) (var 1))

end LeanProofs.IPRA.AnalyticNumberTheory.PhiPower
