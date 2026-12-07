import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.SummatoryPhi
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics

/-!
# Many coprime pairs in a square

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Lemma `lem:conic-coprime-count`: for the number
`G(N)` of pairs `1 ≤ s, t ≤ N` with `gcd(s, t) = 1`, `4 G(N) ≥ N²` for every `N ≥ 1`. "Every pair with gcd
greater than one belongs to at least one of the sets `E_d` ... `#E_d = ⌊N/d⌋²`."

The union bound is read off the Möbius form of the count (`AnalyticNumberTheory/ArithmeticFunctions/Totient/SummatoryPhi.summatory_phi`):
`D⁺(N) = D⁻(N) + G(N)` with `D^±(N) = ∑_{1 ≤ d ≤ N} μ^±(d) ⌊N/d⌋²`. The `d = 1` term gives `D⁺ ≥ N²`; the
`d = 0, 1` terms of `D⁻` vanish and `μ⁻ ≤ 1`, so `D⁻ ≤ ∑_{2 ≤ d ≤ N} ⌊N/d⌋² = Q(N − 1)`, with
`Q(L) = ∑_{i<L} ⌊N/(i+2)⌋²`. Finally `4 Q(N − 1) ≤ 3N²`:

* `mul_quo_le`, `term_bound`: `d ⌊N/d⌋ ≤ N`, and `(M+2)(M+1) ⌊N/(M+2)⌋² ≤ N²`;
* `qinv_step`, `qinv` (the integer form of `∑_{d≥2} 1/d² ≤ 1/4 + ∑_{d≥3} (1/(d−1) − 1/d)`): for every `L`,
  `4 (L+2) Q(L+1) + 4N² ≤ 3N² (L+2)`, by induction (each step multiplies by `L + 2` and cancels it);
* `coprime_count` (`lem:conic-coprime-count`): `N² ≤ 4 G(N)`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.ConicCoprimeCount

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryPhi (DPB DNB inst2_DP inst2_DN summatory_phi)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimePairs (gB3)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om_two_one sq_two_one congrEqb' zero_ne_one')
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- `d ⌊N/d⌋ ≤ N` for `d = d' + 1`. -/
theorem mul_quo_le (N d' : PTm k) : Γ ⊢[PRAAx] le (succ d' * quo N (succ d')) N :=
  Division.mul_quo_le (x := N) (.eqRefl (succ d'))

/-- `(M+2)(M+1) ⌊N/(M+2)⌋² ≤ N²`. -/
theorem term_bound (N M : PTm k) :
    Γ ⊢[PRAAx] le (succ (succ M) * succ M * (quo N (succ (succ M)) * quo N (succ (succ M)))) (N * N) := by
  have a := mul_quo_le (Γ := Γ) N (succ M)
  have b : Γ ⊢[PRAAx] le (succ M * quo N (succ (succ M))) N := by ipra_le!
  have c := le_mul_mono a b
  ipra_le!

/-- The body `⌊N/(i+2)⌋²`, with `N` the parameter. -/
abbrev qB : PTm 2 := quo (var 1) (succ (succ (var 0))) * quo (var 1) (succ (succ (var 0)))

theorem inst2_q (i N : PTm k) : inst2 qB i N = quo N (succ (succ i)) * quo N (succ (succ i)) := by
  simp [inst2]

/-- The invariant `4 (L+2) Q(L+1) + 4N² ≤ 3N² (L+2)`. -/
abbrev QInv (N L : PTm k) : Fm PTm k :=
  le (num 4 * succ (succ L) * ap2 (sumF qB) (succ L) N + num 4 * (N * N))
    (num 3 * (N * N) * succ (succ L))

theorem qinv_base (N : PTm k) : Γ ⊢[PRAAx] QInv N zero := by
  have s1 := sum_succ' (Γ := Γ) qB zero N
  have z := sum_zero (Γ := Γ) qB N
  have a := mul_quo_le (Γ := Γ) N one
  have c := le_mul_mono a a
  rw [inst2_q] at s1
  ipra_le!

theorem qinv_step {N L : PTm k} (ih : Γ ⊢[PRAAx] QInv N L) : Γ ⊢[PRAAx] QInv N (succ L) := by
  have tb := term_bound (Γ := Γ) N (succ L)
  have s := natEq (sum_succ' (Γ := Γ) qB (succ L) N)
  rw [inst2_q] at s
  refine mul_le_cancel (d' := succ L) ?_
  ipra_le (𝔞 L + 3) * sl ih + 4 * sl tb using rw [s]; ring

theorem qinv (N L : PTm k) : Γ ⊢[PRAAx] QInv N L := by
  ipra_induct L
  · exact qinv_base N
  · exact qinv_step Prf.hyp0

/-- The shifted terms of `D⁻`: `[d ≥ 1] μ⁻(d) ⌊N/d⌋² ≤ ⌊N/d⌋²` at `d = i + 2`. -/
theorem shifted_le {m : ℕ} {Δ : List (Fm PTm m)} (v x : PTm m) :
    Δ ⊢[PRAAx] le (inst2 (shiftBody (shiftBody DNB)) v x) (inst2 qB v x) := by
  rw [inst2_shiftBody, inst2_shiftBody, inst2_DN, inst2_q]
  have h1 := eqb_le_one (Γ := Δ) (AnalyticNumberTheory.Mobius.sq (succ (succ (succ v))) (succ (succ v))) zero
  have h2 := eqb_le_one (Γ := Δ) (rem (AnalyticNumberTheory.Mobius.om (succ (succ (succ v))) (succ (succ v))) two) one
  ipra_rw [sg_succ (Γ := Δ) (succ v)]
  have hm := le_mul_mono (le_mul_mono h1 h2) (le_refl (quo x (succ (succ v)) * quo x (succ (succ v))))
  ipra_le!

/-- `lem:conic-coprime-count`: for `N = N₁ + 1`, `N² ≤ 4 G(N)`, with `G(N)` the count of coprime pairs
`1 ≤ s, t ≤ N` (`CoprimePairs`, `SquareLayers.Sq gB3`). -/
theorem coprime_count (N₁ : PTm k) :
    Γ ⊢[PRAAx] le (succ N₁ * succ N₁) (num 4 * SquareLayers.Sq gB3 (succ (succ N₁)) zero) := by
  have hN : Γ ⊢[PRAAx] succ N₁ ≐ succ (pred (succ N₁)) := congrSucc (pred_succ N₁).eqSymm
  have sp := Prf.andE₂ (summatory_phi hN)
  -- Möbius values at `1`
  have mp : Γ ⊢[PRAAx] muP (succ one) (one : PTm k) ≐ one := by
    dsimp only [muP]
    ipra_rw [sq_two_one, om_two_one, rem_zero, eqb_of_eq (.eqRefl zero)]
    ipra_alg
  have mn : Γ ⊢[PRAAx] muN (succ one) (one : PTm k) ≐ zero := by
    dsimp only [muN]
    ipra_rw [sq_two_one, om_two_one, rem_zero, eqb_of_eq (.eqRefl zero), eqb_of_ne zero_ne_one']
    ipra_alg
  -- `D⁺ ≥ N²` from the term `d = 1`
  have q1 := Division.quo_eq_mul (Γ := Γ) (.eqRefl one) (one_mul (succ N₁)).eqSymm
  have t := term_le_sum (Γ := Γ) DPB (i := one) (M := succ (succ N₁)) (x := succ N₁) (by ipra_le!)
  rw [inst2_DP] at t
  have ev : Γ ⊢[PRAAx] (sg one * muP (succ one) one) * (quo (succ N₁) one * quo (succ N₁) one) ≐
      succ N₁ * succ N₁ := by
    ipra_rw [sg_succ (zero : PTm k), mp, q1]
    ipra_alg
  have tP := le_congr ev (.eqRefl _) t
  -- `D⁻ = 0 + 0 + ∑_{i<N₁} DNB(i+2)`
  have e1 := sum_shift (Γ := Γ) DNB (succ N₁) (succ N₁)
  have e2' := sum_shift (Γ := Γ) (shiftBody DNB) N₁ (succ N₁)
  rw [inst2_shiftBody] at e2'
  have z0 : Γ ⊢[PRAAx] inst2 DNB zero (succ N₁) ≐ zero := by
    rw [inst2_DN]
    ipra_rw [sg_zero]
    ipra_alg
  have z1 : Γ ⊢[PRAAx] inst2 DNB (succ zero) (succ N₁) ≐ zero := by
    rw [inst2_DN]
    ipra_rw [mn]
    ipra_alg
  have tS := sum_le_params (Γ := Γ) (shiftBody (shiftBody DNB)) qB (succ N₁) (succ N₁) N₁
    (.allI (.impI (shifted_le _ _)))
  -- `4 Q(N₁) ≤ 3 N²`
  have tQ : Γ ⊢[PRAAx] le (num 4 * ap2 (sumF qB) N₁ (succ N₁)) (num 3 * (succ N₁ * succ N₁)) := by
    ipra_rcases zero_or_succ N₁ as h0 | hL
    · ipra_rw [h0, sum_zero]
      ipra_le!
    · have I := qinv (Γ := (N₁ ≐ succ (pred N₁)) :: Γ) (succ N₁) (pred N₁)
      have eL := natEq hL
      have eQ := natEq (congrAp2 (sumF qB) hL (.eqRefl (succ N₁)))
      refine mul_le_cancel (d' := N₁) ?_
      ipra_le sl I + 4 * (𝔞 N₁ + 1) * (𝔞 N₁ + 1) using
        linear_combination (3 * (𝔞 N₁ + 1) * (𝔞 N₁ + 1) - 4 * 𝔞 (ap2 (sumF qB) (succ (pred N₁)) (succ N₁))) * eL -
          4 * (𝔞 N₁ + 1) * eQ
  ipra_le!

end LeanProofs.IPRA.DiophantineNumberTheory.ConicCoprimeCount
