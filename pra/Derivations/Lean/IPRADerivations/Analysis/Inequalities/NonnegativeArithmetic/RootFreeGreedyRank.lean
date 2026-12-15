import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricSequenceDecay
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricDecayPower
import IPRADerivations.Core.Division
import IPRADerivations.Core.IntCertificates
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.IntCancel
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Foundations.SignedFloor

/-!
# Root-free greedy rank theorems (`lm:th:rank` and `fr:thm:greedy`)

General root-free arithmetic for greedy selection of subspaces from first- and second-moment
bounds (external to `GRH/`):

1. **Two-scalar orbit step (`orbit_step_gain`, `orbit_rank_fraction`)**: derives the per-step
   rational gain `η · l ≤ T` and reached rank fraction `K · v ≤ (K + 1) · ρ(j)` from a mean
   lower bound `ρ ≥ η`, a variance bound `(K + 1) Δ² ≤ v (ρ - η)²`, and a root-free Cauchy–Schwarz
   trace bound without taking square roots.
2. **`199/200` near-isometry greedy lemma (`trace_Z_sq_bound`, `trace_complement_lower`,
   `energy_upper_of_near_isometry`, `greedy_gain_199_200`)**: proves the sharp rank gain
   `(199 / 200) (l / v) a₀ ≤ k` from cleared Hilbert–Schmidt bounds at scale `b ≥ 1000`, purely in
   signed/natural polynomial arithmetic without norm radicals or spectral projections.
3. **Power-test search bound & `8/3`-log budget (`bernoulli_mul_le`, `power_test_search_bound`,
   `decay_enough_199_of_log`, `greedy_rank_fraction_199`)**: bounds the termination index of
   `K · (A ∸ B)^j ≤ A^j` at `j ≤ A · K`, and derives the `199/200` decay condition at the step
   count `⌊240 v logB / (199 a₀ logDen)⌋` from the `8/3` logarithm inequality `logEnough199`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RootFreeGreedyRank

open_ipra
open LeanProofs.IPRA.Analysis.GeometricSequenceDecay
  (rankSequence spreadGain rank_fraction_of_spread transfer_eight_thirds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCore (decay_of_scaled_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Basic natural & integer cancellation helpers -/

/-- Root-free square monotonicity: `x² ≤ y² → x ≤ y` for natural terms. -/
theorem le_of_sq_le_sq {x y : PTm n} (h : Γ ⊢[PRAAx] le (x * x) (y * y)) :
    Γ ⊢[PRAAx] le x y :=
  Common.le_of_sq_le h

private theorem zt_mul_cancel_left_le {c : PTm n} {u v : ZT n}
    (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v)) :
    Γ ⊢[PRAAx] zle u v := by
  have hscaled : Γ ⊢[PRAAx] le (c * (u.pos + v.neg)) (c * (v.pos + u.neg)) := by
    refine le_of_comb (zsl h) ?_ (nn_zsl h)
    rw [zsl_def]
    zsimp
    simp only [toZ_def]
    ipra_simps
    ring
  exact Common.mul_cancel_le hc hscaled

private theorem zt_ofNat_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) :=
  ZT.derive (by simp only [ZT.toZ_ofNat, natEq h])

private theorem pw_two_eq_mul (b : PTm n) : Γ ⊢[PRAAx] pw b two ≐ b * b :=
  Common.pw_two b

private theorem pw_four_eq_mul (b : PTm n) :
    Γ ⊢[PRAAx] pw b (num 4) ≐ pw b two * pw b two := by
  have e : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ two + two := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b two two)

private theorem pw_six_eq_mul (b : PTm n) :
    Γ ⊢[PRAAx] pw b (num 6) ≐ pw b two * (pw b two * pw b two) := by
  have e : Γ ⊢[PRAAx] (num 6 : PTm n) ≐ two + num 4 := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF e (.eqRefl b)).eqTrans
    ((pw_add b two (num 4)).eqTrans (congrMul (.eqRefl _) (pw_four_eq_mul b)))

private theorem pw_eight_eq_mul (b : PTm n) :
    Γ ⊢[PRAAx] pw b (num 8) ≐ pw b (num 4) * pw b (num 4) := by
  have e : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 4 + num 4 := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b (num 4) (num 4))

private theorem pw_twelve_eq_mul (b : PTm n) :
    Γ ⊢[PRAAx] pw b (num 12) ≐ pw b (num 6) * pw b (num 6) := by
  have e : Γ ⊢[PRAAx] (num 12 : PTm n) ≐ num 6 + num 6 := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b (num 6) (num 6))

/-! ## Section 1: Two-Scalar Orbit Rank Theorem (`lm:th:rank`) -/

/-- **Two-scalar orbit lower bound (`lm:th:rank`)**:
from mean lower bound `a₁/b₁ ≤ ρ_num/ρ_den`, variance bound
`(K+1) Δ² ≤ v (ρ - a₁/b₁)²`, complement guard `v ≤ (K+1) l`, and the root-free
Cauchy–Schwarz dichotomy `ρ l ≤ T ∨ (ρ l - T)² ≤ l Δ²`, derive `a₁/b₁ · l ≤ T`
(cleared as `a₁ · l · T_den ≤ b₁ · T_num`) with zero square roots. -/
theorem orbit_step_gain (v K a₁ b₁ ρ_num ρ_den Δ2_num Δ2_den l T_num T_den : PTm n)
    (hb₁ : Γ ⊢[PRAAx] le one b₁)
    (hρd : Γ ⊢[PRAAx] le one ρ_den)
    (hΔd : Γ ⊢[PRAAx] le one Δ2_den)
    (hTd : Γ ⊢[PRAAx] le one T_den)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (hρ : Γ ⊢[PRAAx] le (a₁ * ρ_den) (b₁ * ρ_num))
    (hΔ : Γ ⊢[PRAAx] le ((K + one) * Δ2_num * (b₁ * ρ_den) * (b₁ * ρ_den))
      (v * monus (b₁ * ρ_num) (a₁ * ρ_den) * monus (b₁ * ρ_num) (a₁ * ρ_den) * Δ2_den))
    (hl : Γ ⊢[PRAAx] le v ((K + one) * l))
    (hT : Γ ⊢[PRAAx] le (ρ_num * l * T_den) (T_num * ρ_den) ⋎
      le (monus (ρ_num * l * T_den) (T_num * ρ_den) *
          monus (ρ_num * l * T_den) (T_num * ρ_den) * Δ2_den)
        (l * Δ2_num * (ρ_den * T_den) * (ρ_den * T_den))) :
    Γ ⊢[PRAAx] le (a₁ * l * T_den) (b₁ * T_num) := by
  refine .orE hT ?_ ?_
  · let Δ₁ := le (ρ_num * l * T_den) (T_num * ρ_den) :: Γ
    exact Common.mul_cancel_le hρd.wk
      (by ipra_le 𝔞 l * 𝔞 T_den * sl (hρ.wk : Δ₁ ⊢[PRAAx] _) +
        𝔞 b₁ * sl (Prf.hyp0 : Δ₁ ⊢[PRAAx] _))
  · let gap := monus (ρ_num * l * T_den) (T_num * ρ_den)
    let diff := monus (b₁ * ρ_num) (a₁ * ρ_den)
    let Δ₂ := le (gap * gap * Δ2_den) (l * Δ2_num * (ρ_den * T_den) * (ρ_den * T_den)) :: Γ
    have hsq : Δ₂ ⊢[PRAAx] le (((K + one) * Δ2_den) * ((b₁ * gap) * (b₁ * gap)))
        (((K + one) * Δ2_den) * ((l * T_den * diff) * (l * T_den * diff))) := by
      ipra_le (𝔞 K + 1) * 𝔞 b₁ * 𝔞 b₁ * sl (Prf.hyp0 : Δ₂ ⊢[PRAAx] _) +
        𝔞 l * 𝔞 T_den * 𝔞 T_den * sl (hΔ.wk : Δ₂ ⊢[PRAAx] _) +
        𝔞 l * 𝔞 Δ2_den * 𝔞 diff * 𝔞 diff * 𝔞 T_den * 𝔞 T_den * sl (hl.wk : Δ₂ ⊢[PRAAx] _)
    have hK1 : Δ₂ ⊢[PRAAx] le one ((K + one) * Δ2_den) := by
      ipra_pos with [hΔd.wk]
    have hbgap : Δ₂ ⊢[PRAAx] le (b₁ * gap) (l * T_den * diff) :=
      le_of_sq_le_sq (Common.mul_cancel_le hK1 hsq)
    have hsplit : Δ₂ ⊢[PRAAx] le (ρ_num * l * T_den) (T_num * ρ_den + gap) :=
      Common.le_add_monus _ _
    have ediff : Δ₂ ⊢[PRAAx] b₁ * ρ_num ≐ a₁ * ρ_den + diff :=
      eq_add_of_le hρ.wk
    have hscaled : Δ₂ ⊢[PRAAx] le (ρ_den * (a₁ * l * T_den)) (ρ_den * (b₁ * T_num)) := by
      ipra_le 𝔞 b₁ * sl hsplit + sl hbgap with 𝔞 l * 𝔞 T_den * natEq ediff
    exact Common.mul_cancel_le hρd.wk hscaled

/-- **Two-scalar orbit rank fraction (`lm:th:rank`)**: combines `orbit_step_gain`-based
step decay with `GeometricSequenceDecay.rank_fraction_of_spread`. -/
theorem orbit_rank_fraction (ρ : PTm 2) (a₁ b₁ K v j x : PTm n)
    (hb₁ : Γ ⊢[PRAAx] le one b₁)
    (hab : Γ ⊢[PRAAx] le a₁ b₁)
    (seq : Γ ⊢[PRAAx] rankSequence ρ j v x)
    (spread : Γ ⊢[PRAAx] spreadGain ρ b₁ a₁ K (K + one) v j x)
    (enough : Γ ⊢[PRAAx] le ((K + one) * pw (monus b₁ a₁) j) (pw b₁ j)) :
    Γ ⊢[PRAAx] le (K * v) ((K + one) * inst2 ρ j x) :=
  rank_fraction_of_spread ρ (monus b₁ a₁) b₁ a₁ K (K + one) v j x
    hb₁ (Common.le_add_monus b₁ a₁) (le_refl (K + one)) seq spread enough

/-! ## Section 2: Root-Free `199/200` Greedy Lemma (`fr:thm:greedy`) -/

/-- **Variance identity for `Z = (v / s) A - I` (`rh_global.tex` line 137)**:
from `v tr(A²) ≤ (1 + 9 b^{-4}) s²` and `tr(A) ≥ a₀ - 5 b^{-4} s` with
`(1 - b^{-8}) s ≤ a₀ ≤ s`, derive `tr(Z²) ≤ 21 v b^{-4}` without square roots. -/
theorem trace_Z_sq_bound (v s a₀ b dA dA2 dZ2 : PTm n) (tA tA2 tZ2 : ZT n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] le one s)
    (hdA : Γ ⊢[PRAAx] le one dA)
    (hdA2 : Γ ⊢[PRAAx] le one dA2)
    (ha0_le : Γ ⊢[PRAAx] le a₀ s)
    (h_a0 : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a₀))
    (hA2 : Γ ⊢[PRAAx] zle (ZT.ofNat (v * pw b (num 4)) * tA2)
      (ZT.ofNat ((pw b (num 4) + num 9) * s * s * dA2)))
    (hA1 : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 4) * a₀ * dA) - ZT.ofNat (num 5 * s * dA))
      (ZT.ofNat (pw b (num 4)) * tA))
    (hDefZ2 : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (s * s * dA * dA2) * tZ2)
      (ZT.ofNat dZ2 * (ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
        ZT.ofNat (v * s * s * dA * dA2)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 4)) * tZ2) (ZT.ofNat (num 21 * v * dZ2)) := by
  let b4 := pw b (num 4)
  have hb4 : Γ ⊢[PRAAx] le one b4 := pw_one_le hb (num 4)
  have hb8_eq : Γ ⊢[PRAAx] pw b (num 8) ≐ b4 * b4 := pw_eight_eq_mul b
  have hb8_1 : Γ ⊢[PRAAx] le one (b4 * b4) := by ipra_pos with [hb4]
  have ha0' : Γ ⊢[PRAAx] zle (ZT.ofNat (b4 * b4 * s) - ZT.ofNat s) (ZT.ofNat (b4 * b4 * a₀)) := by
    have h1 : Γ ⊢[PRAAx] le (b4 * b4 * s) (b4 * b4 * a₀ + s) := by
      have hm : Γ ⊢[PRAAx] le (monus (b4 * b4) one * s) (b4 * b4 * a₀) :=
        le_congr (congrMul (congrMonus hb8_eq (.eqRefl one)) (.eqRefl s))
          (congrMul hb8_eq (.eqRefl a₀)) h_a0
      have e : Γ ⊢[PRAAx] monus (b4 * b4) one + one ≐ b4 * b4 :=
        (add_comm (monus (b4 * b4) one) one).eqTrans (eq_add_of_le hb8_1).eqSymm
      ipra_le sl hm with 𝔞 s * natEq e
    ipra_zle sl h1
  have hDef_le : Γ ⊢[PRAAx] zle (ZT.ofNat (s * s * dA * dA2) * tZ2)
      (ZT.ofNat dZ2 * (ZT.ofNat (v * v * dA) * tA2 - ZT.ofNat (two * v * s * dA2) * tA +
        ZT.ofNat (v * s * s * dA * dA2))) := by
    have eDef := ZT.toZ_eq hDefZ2
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat] at eDef
    refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    zsimp
    linear_combination -eDef
  have h2b4 : Γ ⊢[PRAAx] le two (two * b4) := by ipra_le! with [hb4]
  have hComb : Γ ⊢[PRAAx] zle
      (ZT.ofNat (b4 * s * s * dA * dA2) * (ZT.ofNat b4 * tZ2))
      (ZT.ofNat (b4 * s * s * dA * dA2) * ZT.ofNat (num 21 * v * dZ2)) := by
    ipra_zle 𝔞 (b4 * v * dA * dZ2) * zsl hA2 +
      𝔞 (two * v * s * dA2 * dZ2 * b4) * zsl hA1 +
      𝔞 (two * v * s * dA2 * dZ2 * dA) * zsl ha0' +
      𝔞 (v * s * s * dA * dA2 * dZ2) * sl h2b4 +
      𝔞 (b4 * b4) * zsl hDef_le
  have hFactor : Γ ⊢[PRAAx] le one (b4 * s * s * dA * dA2) := by
    ipra_pos with [hb4, hs, hdA, hdA2]
  exact zt_mul_cancel_left_le hFactor hComb

/-- **Complement trace bound from `(Z + D_l / 200)² ≥ 0`**. -/
theorem trace_complement_lower (l d : PTm n) (tZ2 tDZ : ZT n)
    (hsq : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (ZT.ofNat (num 40000) * tZ2 + ZT.ofNat (num 400) * tDZ + ZT.ofNat (l * d))) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (l * d) + ZT.ofNat (num 40000) * tZ2))
      (ZT.ofNat (num 400) * tDZ) := by
  ipra_zle zsl hsq

/-- **Upper energy bound (`tr(C_k P₀^* P₀) ≤ k + b^{-6} s`) from `(P₀^* P₀ - I - b^{-6} C_k)² ≥ 0`**. -/
theorem energy_upper_of_near_isometry (b k s dE : PTm n) (tDelta2 tCkDelta tE : ZT n)
    (hk : Γ ⊢[PRAAx] le k s)
    (hdE : Γ ⊢[PRAAx] le one dE)
    (hDelta : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 12)) * tDelta2) (ZT.ofNat (s * dE)))
    (hSq : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (ZT.ofNat (pw b (num 12)) * tDelta2 - ZT.ofNat (two * pw b (num 6)) * tCkDelta +
        ZT.ofNat (k * dE)))
    (hContr : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6)) * (ZT.ofNat (k * dE) + tCkDelta))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6) * k * dE + s * dE)) := by
  have h12_6 : Γ ⊢[PRAAx] pw b (num 12) ≐ pw b (num 6) * pw b (num 6) :=
    pw_twelve_eq_mul b
  have hD' : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6) * pw b (num 6)) * tDelta2) (ZT.ofNat (s * dE)) := by
    refine zle_of_comb (zsl hDelta) ?_ (nn_zsl hDelta)
    rw [zsl_def]
    zsimp; ipra_simps
    rw [natEq h12_6]
    ipra_simps
  have hS' : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (ZT.ofNat (pw b (num 6) * pw b (num 6)) * tDelta2 -
        ZT.ofNat (two * pw b (num 6)) * tCkDelta + ZT.ofNat (k * dE)) := by
    refine zle_of_comb (zsl hSq) ?_ (nn_zsl hSq)
    rw [zsl_def]
    zsimp; ipra_simps
    rw [natEq h12_6]
    ipra_simps
  have h2 : Γ ⊢[PRAAx] zle (ZT.ofNat two * (ZT.ofNat (pw b (num 6)) * tE))
      (ZT.ofNat two * ZT.ofNat (pw b (num 6) * k * dE + s * dE)) := by
    ipra_zle zsl hD' + zsl hS' + 2 * zsl hContr + sl hk * 𝔞 dE
  refine zle_of_comb_two (zsl h2) ?_ (nn_zsl h2)
  zsimp
  simp only [two, one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
  ring

/-- **Root-free `199/200` greedy step (`fr:thm:greedy`)**:
at `b ≥ 1000`, `K ≤ b²`, missing dimension `v ≤ K · l`, `tr(Z²) ≤ 21 v b^{-4}`,
`tr(D_l Z) ≥ -l/400 - 100 tr(Z²)`, `energy ≥ (s/v)(tr(D_l Z) + l)`, and `energy ≤ k + b^{-6} s`,
conclude `199 · l · s ≤ 200 · v · k` and `199 · l · a₀ ≤ 200 · v · k` without square roots. -/
theorem greedy_gain_199_200 (v s a₀ b K l k dZ dE : PTm n) (tZ2 tDZ tE : ZT n)
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hs : Γ ⊢[PRAAx] le one s)
    (ha0 : Γ ⊢[PRAAx] le a₀ s)
    (hK : Γ ⊢[PRAAx] le K (pw b two))
    (hl : Γ ⊢[PRAAx] le v (K * l))
    (hdZ : Γ ⊢[PRAAx] le one dZ)
    (hdE : Γ ⊢[PRAAx] le one dE)
    (hZ2 : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 4)) * tZ2) (ZT.ofNat (num 21 * v * dZ)))
    (hDZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat (l * dZ) + ZT.ofNat (num 40000) * tZ2))
      (ZT.ofNat (num 400) * tDZ))
    (hE_lower : Γ ⊢[PRAAx] zle (ZT.ofNat (s * dE) * (tDZ + ZT.ofNat (l * dZ)))
      (ZT.ofNat (v * dZ) * tE))
    (hE_upper : Γ ⊢[PRAAx] zle (ZT.ofNat (pw b (num 6)) * tE)
      (ZT.ofNat (pw b (num 6) * k * dE + s * dE))) :
    Γ ⊢[PRAAx] le (num 199 * l * s) (num 200 * v * k) ⋏
      le (num 199 * l * a₀) (num 200 * v * k) := by
  let b2 := pw b two
  have hb4_eq : Γ ⊢[PRAAx] pw b (num 4) ≐ b2 * b2 := pw_four_eq_mul b
  have hb6_eq : Γ ⊢[PRAAx] pw b (num 6) ≐ b2 * (b2 * b2) := pw_six_eq_mul b
  have hb2_min : Γ ⊢[PRAAx] le (num 1000000) b2 := by
    have hmul : Γ ⊢[PRAAx] le (num 1000 * num 1000) (b * b) := Common.mul_le_mul hb hb
    have e : Γ ⊢[PRAAx] (num 1000 * num 1000 : PTm n) ≐ num 1000000 := by
      apply deriveNat; ipra_simps; norm_num
    exact le_congr e (pw_two_eq_mul b).eqSymm hmul
  have hb2_pos : Γ ⊢[PRAAx] le one b2 := le_trans (OrderTactics.one_le_num (by decide)) hb2_min
  have hZ2' : Γ ⊢[PRAAx] zle (ZT.ofNat (b2 * b2) * tZ2) (ZT.ofNat (num 21 * v * dZ)) := by
    refine zle_of_comb (zsl hZ2) ?_ (nn_zsl hZ2)
    rw [zsl_def]
    zsimp; ipra_simps
    rw [natEq hb4_eq]
    ipra_simps
  have hEu' : Γ ⊢[PRAAx] zle (ZT.ofNat (b2 * b2 * b2) * tE)
      (ZT.ofNat (b2 * b2 * b2 * k * dE + s * dE)) := by
    have hb6_assoc : Γ ⊢[PRAAx] pw b (num 6) ≐ b2 * b2 * b2 :=
      hb6_eq.eqTrans (mul_assoc _ _ _).eqSymm
    refine zle_of_comb (zsl hE_upper) ?_ (nn_zsl hE_upper)
    rw [zsl_def]
    zsimp; ipra_simps
    rw [natEq hb6_assoc]
    ipra_simps
  have hvl : Γ ⊢[PRAAx] le v (b2 * l) := le_trans hl (by ipra_le 𝔞 l * sl hK)
  have hThresh : Γ ⊢[PRAAx] le ((num 840000 * b2 + num 400) * v) (b2 * b2 * b2 * l) := by
    ipra_le (840000 * 𝔞 b2 + 400) * sl hvl + 𝔞 (b2 * b2 * l) * sl hb2_min +
      159600 * 𝔞 b2 * 𝔞 b2 * 𝔞 l + 400 * 𝔞 b2 * 𝔞 l * sl hb2_pos
  have hScaledZ : Γ ⊢[PRAAx] zle
      (ZT.ofNat ((two * b2 * b2 * b2 * dZ * dE) * (num 199 * l * s)))
      (ZT.ofNat ((two * b2 * b2 * b2 * dZ * dE) * (num 200 * v * k))) := by
    ipra_zle 400 * 𝔞 (b2 * b2 * b2) * zsl hE_lower +
      𝔞 (b2 * b2 * b2 * s * dE) * zsl hDZ +
      40000 * 𝔞 (b2 * s * dE) * zsl hZ2' +
      400 * 𝔞 (v * dZ) * zsl hEu' +
      𝔞 (s * dZ * dE) * sl hThresh
  have hScaled : Γ ⊢[PRAAx] le ((two * b2 * b2 * b2 * dZ * dE) * (num 199 * l * s))
      ((two * b2 * b2 * b2 * dZ * dE) * (num 200 * v * k)) :=
    le_congr (add_zero _) (add_zero _) hScaledZ
  have hFac : Γ ⊢[PRAAx] le one (two * b2 * b2 * b2 * dZ * dE) := by
    ipra_pos with [hb2_pos, hdZ, hdE]
  have hMain : Γ ⊢[PRAAx] le (num 199 * l * s) (num 200 * v * k) :=
    Common.mul_cancel_le hFac hScaled
  exact .andI hMain (le_trans (by ipra_le 199 * 𝔞 l * sl ha0) hMain)

/-! ## Section 3: Search Bound & `8/3`-Logarithm Step Count for `199/200` -/

/-- Bernoulli product inequality without subtraction: `R^j · (R + j · B) ≤ R · (R + B)^j`. -/
theorem bernoulli_mul_le (R B j : PTm n) :
    Γ ⊢[PRAAx] le (pw R j * (R + j * B)) (R * pw (R + B) j) := by
  let P : Fm PTm (n + 1) :=
    le (pw (Syn.shift R) (var 0) * (Syn.shift R + var 0 * Syn.shift B))
      (Syn.shift R * pw (Syn.shift R + Syn.shift B) (var 0))
  have all : Γ ⊢[PRAAx] P.all := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      refine le_congr ?_ ?_ (le_refl R)
      · exact (((congrMul (pw_zero R) (congrAdd (.eqRefl R) (zero_mul B))).eqTrans
          (one_mul _)).eqTrans (add_zero R)).eqSymm
      · exact ((congrMul (.eqRefl R) (pw_zero (R + B))).eqTrans (Common.mul_one_right R)).eqSymm
    · simp only [P, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let R' := Syn.shift R
      let B' := Syn.shift B
      let Δ := P :: Γ.map Fm.shift
      have hStep : Δ ⊢[PRAAx] le (pw R' (succ (var 0)) * (R' + succ (var 0) * B'))
          ((pw R' (var 0) * (R' + var 0 * B')) * (R' + B')) := by
        refine le_of_eq_add (d := pw R' (var 0) * (var 0) * B' * B') ?_
        refine withEq (pw_succ (Γ := Δ) R' (var 0)) fun e1 =>
          withEq (succ_mul (Γ := Δ) (var 0) B') fun e2 => ?_
        apply deriveNat; ipra_simps; rw [e1, e2]; ring
      have hMid : Δ ⊢[PRAAx] le ((pw R' (var 0) * (R' + var 0 * B')) * (R' + B'))
          ((R' * pw (R' + B') (var 0)) * (R' + B')) :=
        mul_le_mul_right (R' + B') Prf.hyp0
      exact le_congr (.eqRefl _)
        ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl R') (pw_succ (R' + B') (var 0)).eqSymm))
        (le_trans hStep hMid)
  simpa only [P, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using all.allE j

/-- **Elementary search bound (`rh_global.tex` line 159)**:
if `1 ≤ B ≤ A` and `1 ≤ K`, then `A · K` steps suffice for `K · (A ∸ B)^j ≤ A^j`. -/
theorem power_test_search_bound (A B K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hBA : Γ ⊢[PRAAx] le B A)
    (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (K * pw (monus A B) (A * K)) (pw A (A * K)) := by
  let R := monus A B
  have hA : Γ ⊢[PRAAx] le one A := le_trans hB hBA
  have hR_le_A : Γ ⊢[PRAAx] le R A := Common.monus_le_self A B
  have hRA : Γ ⊢[PRAAx] R + B ≐ A :=
    (add_comm R B).eqTrans (eq_add_of_le hBA).eqSymm
  refine .orE (zero_or_succ R) ?_ ?_
  · let Δ₀ := (R ≐ zero) :: Γ
    have hAK_pos : Δ₀ ⊢[PRAAx] le one (A * K) := by ipra_pos with [hA.wk, hK.wk]
    have hAK_succ : Δ₀ ⊢[PRAAx] A * K ≐ succ (pred (A * K)) := Common.pos_of_one_le hAK_pos
    have hzero_pw : Δ₀ ⊢[PRAAx] pw R (A * K) ≐ zero := by
      have hp : Δ₀ ⊢[PRAAx] pw R (succ (pred (A * K))) ≐ zero :=
        (pw_succ R _).eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
      exact (congrAp2 powF hAK_succ (.eqRefl R)).eqTrans hp
    exact le_congr ((congrMul (.eqRefl K) hzero_pw).eqTrans (mul_zero K)).eqSymm (.eqRefl _)
      (zero_le _)
  · let Δ₁ := (R ≐ succ (pred R)) :: Γ
    have hR1 : Δ₁ ⊢[PRAAx] le one R := Common.one_le_of_pos Prf.hyp0
    have hBern : Δ₁ ⊢[PRAAx] le (pw R (A * K) * (R + A * K * B)) (R * pw A (A * K)) :=
      le_congr (.eqRefl _) (congrMul (.eqRefl R) (congrAp2 powF (.eqRefl _) hRA.wk))
        (bernoulli_mul_le R B (A * K))
    have hMul : Δ₁ ⊢[PRAAx] le (R * (K * pw R (A * K))) (R * pw A (A * K)) := by
      ipra_le sl hBern +
        𝔞 (pw R (A * K)) * 𝔞 A * 𝔞 K * sl hB.wk +
        𝔞 (pw R (A * K)) * 𝔞 K * sl hR_le_A.wk +
        𝔞 (pw R (A * K)) * sl (zero_le (Γ := Δ₁) R)
    exact Common.mul_cancel_le hR1 hMul

/-- Logarithm inequality at ratio `199/200` (with target step numerator `K ≥ 1`):
`(8 K)^(5 logDen) · 3^(6 logB) ≤ 8^(6 logB) · 3^(5 logDen)`. -/
def logEnough199 (K logB logDen : PTm n) : Fm PTm n :=
  le (pw (num 8 * K) (num 5 * logDen) * pw (num 3) (num 6 * logB))
    (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen))

/-- Optimal greedy step budget for constant `240/199` (`rh_global.tex` line 132):
`⌊240 · v · logB / (199 · a₀ · logDen)⌋`. -/
def greedyStepCount199 (v a₀ logB logDen : PTm n) : PTm n :=
  quo (num 240 * v * logB) (num 199 * a₀ * logDen)

/-- The step count obeys the exact budget `199 · j · a₀ · logDen ≤ 240 · v · logB`. -/
theorem greedyStepCount199_budget (v a₀ logB logDen : PTm n)
    (ha₀ : Γ ⊢[PRAAx] le one a₀) (hD : Γ ⊢[PRAAx] le one logDen) :
    Γ ⊢[PRAAx] le (num 199 * greedyStepCount199 v a₀ logB logDen * a₀ * logDen)
      (num 240 * v * logB) := by
  unfold greedyStepCount199
  have hden : Γ ⊢[PRAAx] le one (num 199 * a₀ * logDen) := by ipra_pos with [ha₀, hD]
  exact le_congr (by ipra_ring) (.eqRefl _)
    (Division.quo_mul_le (x := num 240 * v * logB) (Common.pos_of_one_le hden))

/-- **Decay power inequality from `logEnough199` at `greedyStepCount199` (`fr:thm:greedy`)**:
from `1 ≤ v`, `1 ≤ a₀`, `1 ≤ logDen`, `199 · a₀ ≤ 200 · v`, and `logEnough199 K logB logDen`,
derive `K · (200 v ∸ 199 a₀)^j ≤ (200 v)^j` for `j = greedyStepCount199 v a₀ logB logDen`. -/
theorem decay_enough_199_of_log (K v a₀ logB logDen : PTm n)
    (hv : Γ ⊢[PRAAx] le one v)
    (ha₀ : Γ ⊢[PRAAx] le one a₀)
    (hD : Γ ⊢[PRAAx] le one logDen)
    (hRate : Γ ⊢[PRAAx] le (num 199 * a₀) (num 200 * v))
    (hLog : Γ ⊢[PRAAx] logEnough199 K logB logDen) :
    let j := greedyStepCount199 v a₀ logB logDen
    Γ ⊢[PRAAx] le (K * pw (monus (num 200 * v) (num 199 * a₀)) j) (pw (num 200 * v) j) := by
  intro j
  have hq : Γ ⊢[PRAAx] le one (num 200 * v) := by ipra_pos with [hv]
  have hden : Γ ⊢[PRAAx] le one (num 199 * a₀ * logDen) := by ipra_pos with [ha₀, hD]
  have hlt : Γ ⊢[PRAAx] lt (num 240 * v * logB) ((num 199 * a₀ * logDen) * succ j) :=
    Division.lt_mul_succ_quo (x := num 240 * v * logB) (Common.pos_of_one_le hden)
  have e200 : Γ ⊢[PRAAx] num 5 * logDen * (num 40 * v) ≐ num 200 * v * logDen := by
    apply deriveNat; ipra_simps; ring
  have e240 : Γ ⊢[PRAAx] num 6 * logB * (num 40 * v) ≐ num 240 * v * logB := by
    apply deriveNat; ipra_simps; ring
  have hL : Γ ⊢[PRAAx]
      pw (pw (num 8 * K) (num 5 * logDen) * pw (num 3) (num 6 * logB)) (num 40 * v) ≐
      pw (num 8) (num 200 * v * logDen) * pw K (num 200 * v * logDen) *
        pw (num 3) (num 240 * v * logB) := by
    have h8K : Γ ⊢[PRAAx] pw (pw (num 8 * K) (num 5 * logDen)) (num 40 * v) ≐
        pw (num 8) (num 200 * v * logDen) * pw K (num 200 * v * logDen) :=
      (pw_pow (num 8 * K) (num 5 * logDen) (num 40 * v)).eqTrans
        ((congrAp2 powF e200 (.eqRefl (num 8 * K))).eqTrans
          (pw_mul_bases (num 8) K (num 200 * v * logDen)))
    have h3 : Γ ⊢[PRAAx] pw (pw (num 3) (num 6 * logB)) (num 40 * v) ≐
        pw (num 3) (num 240 * v * logB) :=
      (pw_pow (num 3) (num 6 * logB) (num 40 * v)).eqTrans
        (congrAp2 powF e240 (.eqRefl (num 3)))
    exact (pw_mul_bases _ _ (num 40 * v)).eqTrans (congrMul h8K h3)
  have hR : Γ ⊢[PRAAx]
      pw (pw (num 8) (num 6 * logB) * pw (num 3) (num 5 * logDen)) (num 40 * v) ≐
      pw (num 8) (num 240 * v * logB) * pw (num 3) (num 200 * v * logDen) := by
    have h8 : Γ ⊢[PRAAx] pw (pw (num 8) (num 6 * logB)) (num 40 * v) ≐
        pw (num 8) (num 240 * v * logB) :=
      (pw_pow (num 8) (num 6 * logB) (num 40 * v)).eqTrans
        (congrAp2 powF e240 (.eqRefl (num 8)))
    have h3 : Γ ⊢[PRAAx] pw (pw (num 3) (num 5 * logDen)) (num 40 * v) ≐
        pw (num 3) (num 200 * v * logDen) :=
      (pw_pow (num 3) (num 5 * logDen) (num 40 * v)).eqTrans
        (congrAp2 powF e200 (.eqRefl (num 3)))
    exact (pw_mul_bases _ _ (num 40 * v)).eqTrans (congrMul h8 h3)
  have atScale : Γ ⊢[PRAAx] le
      (pw (num 8) (num 200 * v * logDen) * pw K (num 200 * v * logDen) *
        pw (num 3) (num 240 * v * logB))
      (pw (num 8) (num 240 * v * logB) * pw (num 3) (num 200 * v * logDen)) :=
    le_congr hL hR (pw_le_pw (num 40 * v) hLog)
  have hFits : Γ ⊢[PRAAx] le (num 240 * v * logB)
      (num 199 * a₀ * (j * logDen) + num 200 * v * logDen) := by
    ipra_le sl (le_of_lt hlt) + 𝔞 logDen * sl hRate
  have hCore : Γ ⊢[PRAAx] le
      (pw K (num 200 * v * logDen) * pw (num 3) (num 199 * a₀ * (j * logDen)))
      (pw (num 8) (num 199 * a₀ * (j * logDen))) :=
    transfer_eight_thirds (pw K (num 200 * v * logDen)) (num 199 * a₀ * (j * logDen))
      (num 240 * v * logB) (num 200 * v * logDen)
      (monus (num 199 * a₀ * (j * logDen) + num 200 * v * logDen) (num 240 * v * logB))
      (eq_add_of_le hFits) atScale
  exact decay_of_scaled_power (num 200 * v) (num 199 * a₀) j K logDen hq hD hCore

/-- **Complete `199/200` greedy selection**:
combines `rank_fraction_of_spread`, `decay_enough_199_of_log`, and `greedyStepCount199_budget`
to obtain `(K ∸ 1) · v ≤ K · ρ(j)` and `199 · j · a₀ · logDen ≤ 240 · v · logB` at
`j = greedyStepCount199 v a₀ logB logDen`. -/
theorem greedy_rank_fraction_199 (ρ : PTm 2) (K v a₀ logB logDen x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (hv : Γ ⊢[PRAAx] le one v)
    (ha₀ : Γ ⊢[PRAAx] le one a₀)
    (hD : Γ ⊢[PRAAx] le one logDen)
    (hRate : Γ ⊢[PRAAx] le (num 199 * a₀) (num 200 * v))
    (seq : Γ ⊢[PRAAx] rankSequence ρ (greedyStepCount199 v a₀ logB logDen) v x)
    (spread : Γ ⊢[PRAAx] spreadGain ρ (num 200 * v) (num 199 * a₀)
      (monus K one) K v (greedyStepCount199 v a₀ logB logDen) x)
    (hLog : Γ ⊢[PRAAx] logEnough199 K logB logDen) :
    let j := greedyStepCount199 v a₀ logB logDen
    Γ ⊢[PRAAx] le (monus K one * v) (K * inst2 ρ j x) ⋏
      le (num 199 * j * a₀ * logDen) (num 240 * v * logB) := by
  intro j
  have hE : Γ ⊢[PRAAx] le (monus K one + one) K :=
    le_congr (.eqRefl _) ((add_comm (monus K one) one).eqTrans (eq_add_of_le hK).eqSymm)
      (le_refl (monus K one + one))
  have hDecay := decay_enough_199_of_log K v a₀ logB logDen hv ha₀ hD hRate hLog
  have hRank := rank_fraction_of_spread ρ (monus (num 200 * v) (num 199 * a₀)) (num 200 * v)
    (num 199 * a₀) (monus K one) K v j x (by ipra_pos with [hv])
    (Common.le_add_monus _ _) hE seq spread hDecay
  exact .andI hRank (greedyStepCount199_budget v a₀ logB logDen ha₀ hD)

#print axioms le_of_sq_le_sq
#print axioms orbit_step_gain
#print axioms orbit_rank_fraction
#print axioms trace_Z_sq_bound
#print axioms trace_complement_lower
#print axioms energy_upper_of_near_isometry
#print axioms greedy_gain_199_200
#print axioms bernoulli_mul_le
#print axioms power_test_search_bound
#print axioms greedyStepCount199_budget
#print axioms decay_enough_199_of_log
#print axioms greedy_rank_fraction_199

end LeanProofs.IPRA.Analysis.RootFreeGreedyRank
