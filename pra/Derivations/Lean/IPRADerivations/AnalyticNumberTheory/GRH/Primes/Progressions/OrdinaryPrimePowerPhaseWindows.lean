import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerPartialBound

/-! Bounding the phase intervals `[2πk - 1/2, 2πk + 1/2]` in a log dilation window of length `L`:
window widths lie between `1/H` and `16`, adjacent gaps lie between `(2π - 1)/H` and
`16(2π - 1)`, a `1 - φ²/2 ≥ 3/4` cosine floor holds up to `|φ| ≤ 5/8` (allowing `1/8` drift),
and the full-interval count exceeds `L/(32π) - 2`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseIntervalCount (D y Pπ Qπ L : PTm n) :=
  monus (quo (L*y*Qπ) (D*Pπ)) one

theorem window_width_bounds (H D y _Pπ Qπ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Qπ) (hlo : Γ ⊢[PRAAx] lt D (num 16*y))
    (hhi : Γ ⊢[PRAAx] le y (H*D)) :
    Γ ⊢[PRAAx] le (y*Qπ) (H*D*Qπ) ⋏ lt (D*Qπ) (num 16*y*Qπ) := by
  refine .andI (by ipra_le 𝔞 Qπ * sl hhi) (by ipra_le 𝔞 Qπ * sl hlo + sl hQ)

theorem window_gap_bounds (H D y Pπ Qπ : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hπ : Γ ⊢[PRAAx] lt Qπ Pπ)
    (hlo : Γ ⊢[PRAAx] lt D (num 16*y)) (hhi : Γ ⊢[PRAAx] le y (H*D)) :
    Γ ⊢[PRAAx] le one (monus Pπ Qπ*D) ⋏ le (monus Pπ Qπ*y) (monus Pπ Qπ*H*D) ⋏
      lt (monus Pπ Qπ*D) (num 16*monus Pπ Qπ*y) := by
  have hgap : Γ ⊢[PRAAx] le one (monus Pπ Qπ) := Common.one_le_monus_of_lt _ _ hπ
  refine .andI (Common.one_le_mul _ _ hgap hD)
    (.andI (by ipra_le 𝔞 (monus Pπ Qπ) * sl hhi) (by ipra_le 𝔞 (monus Pπ Qπ) * sl hlo + sl hgap))

theorem cosine_floor_three_quarters (a b : PTm n)
    (_hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le (num 8*a) (num 5*b)) :
    Γ ⊢[PRAAx] le (num 6*b*b+num 4*a*a) (num 8*b*b) ⋏
      le (num 3*(two*b*b)) (num 4*monus (two*b*b) (a*a)) := by
  have g1 : Γ ⊢[PRAAx] le (num 6*b*b+num 4*a*a) (num 8*b*b) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 16) by ipra_le!)
    ipra_le (8 * 𝔞 a + 5 * 𝔞 b) * sl hab + 7 * 𝔞 b * 𝔞 b
  refine .andI g1 ?_
  have hsq : Γ ⊢[PRAAx] le (a*a) (two*b*b) := by ipra_le sl g1 + 3 * 𝔞 a * 𝔞 a
  have heq := eq_add_of_le hsq
  ipra_le sl g1 with 4 * natEq heq

theorem phase_window_count_lower (D y Pπ Qπ L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one Pπ) (_hQ : Γ ⊢[PRAAx] le one Qπ)
    (hy : Γ ⊢[PRAAx] lt D (num 16*y)) :
    Γ ⊢[PRAAx] lt (L*Qπ) (num 16*Pπ*(phaseIntervalCount D y Pπ Qπ L+two)) := by
  let q := quo (L*y*Qπ) (D*Pπ)
  let K := phaseIntervalCount D y Pπ Qπ L + two
  have hDP := Common.pos_of_one_le (Common.one_le_mul _ _ hD hP)
  have hquo := Division.lt_mul_succ_quo (x := L*y*Qπ) hDP
  have hstep : Γ ⊢[PRAAx] le (succ q) K := by
    have hmon := Common.le_add_monus (Γ := Γ) q one
    change Γ ⊢[PRAAx] le (succ q) (monus q one + two)
    ipra_le sl hmon
  have hlt : Γ ⊢[PRAAx] lt (L*y*Qπ) (D*Pπ*K) :=
    lt_of_lt_of_le hquo (mul_le_mul_left (D*Pπ) hstep)
  ipra_cases (lt_or_le (L*Qπ) (num 16*Pπ*K)) as [ok,bad] with [hlt,hy]
  · exact ok
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl hlt + 𝔞 Pπ * 𝔞 K * sl hy + 𝔞 y * sl bad + 𝔞 Pπ * 𝔞 K

#print axioms window_width_bounds
#print axioms window_gap_bounds
#print axioms cosine_floor_three_quarters
#print axioms phase_window_count_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
