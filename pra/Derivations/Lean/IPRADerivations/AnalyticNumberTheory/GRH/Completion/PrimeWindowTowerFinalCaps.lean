import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalScale

/-!
# The constant of the contour argument against the kernel at the centre

Notation of `PrimeWindowTowerFinalScale`: `N = scale W`, `A₀ = levelExponent A`, `V = N^A₀`; the
level `q = M^e` and the number `B = W^A` are at most `V`.

* `contourCap A W = 5000·V³`: the constant `A'` of the contour argument.
* `tail_cap_le`: `1 + tailCap q V ≤ 5000·V³` (the right part of the circle, with `Us = V`).
* `shallow_cap_le`: `shallowCap M e 0 N B ≤ 5000·V³` (the rest of the circle).
* `center_large`: with `d = 4·V`, `p = V·2·(22·N²)`, so that `p/d = 11·N²`, and
  `j = centerIndex A = 3·A₀ + 4 ≤ N`,

      (A' + 3)·j!·d^j ≤ p^j.

  The term `(p/d)^j/j!` of the exponential series is at least `(11·N)^j ≥ 11^4·V³`. The index `j` is
  fixed when the exponent `A` is fixed, and `N` is a power of `W`; therefore the inequality holds for
  all large `W`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GeneratedExponentTables (count)
open PrimeWindowTowerFinalScale
open PrimeWindowTowerLeftHead (headCap)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerScheduleClassSum (towerThreshold)
open PrimeWindowTowerStripBound (shallowCap)
open PrimeWindowTowerWindowTail (tailCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant of the contour argument. -/
def contourCap (A W : PTm n) : PTm n := num 5000*(bulk A W*(bulk A W*bulk A W))

/-- **The constant on the right part of the circle.** -/
theorem tail_cap_le (q V : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le q V) :
    Γ ⊢[PRAAx] le (one+tailCap q V) (num 5000*(V*(V*V))) := by
  have hV1 := le_trans hq hV
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos [hV1]
  ipra_le! with [le_trans (count_le q hq) hV, hV1, hVV] using [tailCap]

/-- **The constant on the rest of the circle.** -/
theorem shallow_cap_le (M e A₀ J N V B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hq : Γ ⊢[PRAAx] le one (pw M e)) (hV : Γ ⊢[PRAAx] le (pw M e) V)
    (hB : Γ ⊢[PRAAx] le B V) (hNV : Γ ⊢[PRAAx] le (N*N) V)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (shallowCap M e J N B) (num 5000*(V*(V*V))) := by
  let C := V*(V*V)
  have hV1 := le_trans hq hV
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos [hV1]
  have hNN : Γ ⊢[PRAAx] le N V := by ipra_le! with [hN, hNV]
  have diskC : Γ ⊢[PRAAx] le (diskCap M e J N) (num 4*C) :=
    le_trans (disk_cap_le M A₀ e J N V hq hV level large) (by ipra_le! with [hNV, hNN, hV1, hVV] using [C])
  have headC : Γ ⊢[PRAAx] le (headCap (pw M e) B) (num 4*C) :=
    le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
      (Common.mul_le_mul (mul_le_mul_left two (Common.mul_le_mul hB (le_trans (count_le (pw M e) hq) hV)))
        (by ipra_le! with [hV1, hB] : Γ ⊢[PRAAx] le (one+B) (two*V)))
  have unitV : Γ ⊢[PRAAx] le one (V*(V*V)) := by ipra_pos [hV1]
  ipra_le! with [diskC, headC, unitV] using [shallowCap, C]

/-- `A' + 3 ≤ (11·N)^j`. -/
theorem cap_below_power (A W : PTm n) :
    Γ ⊢[PRAAx] le ((one+contourCap A W)+two) (pw (num 11*scale W) (centerIndex A)) := by
  let N := scale W; let V := bulk A W; let C := V*(V*V)
  have hC : Γ ⊢[PRAAx] le one (V*(V*V)) := by ipra_pos [bulk_positive (Γ := Γ) A W]
  have cube : Γ ⊢[PRAAx] pw N (num 3*levelExponent A) ≐ C :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (num 3*levelExponent A : PTm n) ≐
        levelExponent A+(levelExponent A+levelExponent A)) (.eqRefl N)).eqTrans
      ((pw_add _ _ _).eqTrans (congrMul (.eqRefl _) (pw_add _ _ _)))
  have product : Γ ⊢[PRAAx] le (C*num 14641) (pw (num 11*N) (centerIndex A)) :=
    le_congr (.eqRefl _) (pw_add _ _ _).eqSymm
      (Common.mul_le_mul (le_congr cube (.eqRefl _) (pw_le_pw _ (by ipra_le! : Γ ⊢[PRAAx] le N (num 11*N))))
        (le_congr (pw_numeral 11 4) (.eqRefl _)
          (pw_le_pw (num 4) (by ipra_le! with [scale_positive (Γ := Γ) W] : Γ ⊢[PRAAx] le (num 11) (num 11*N)))))
  have pay : Γ ⊢[PRAAx] le ((one+contourCap A W)+two) (C*num 14641) := by
    ipra_le! with [hC] using [contourCap, C, V]
  exact le_trans pay product

/-- **The kernel at the centre is larger than the constant of the contour argument.** -/
theorem center_large (M A W : PTm n) (large : Γ ⊢[PRAAx] le (threshold M A) W) :
    Γ ⊢[PRAAx]
      le (((one+contourCap A W)+two)*(fact (centerIndex A)*pw (num 4*bulk A W) (centerIndex A)))
        (pw (bulk A W*(two*(num 22*(scale W*scale W)))) (centerIndex A)) :=
  let N := scale W; let V := bulk A W; let j := centerIndex A
  have base : Γ ⊢[PRAAx] V*(two*(num 22*(N*N))) ≐ ((num 11*N)*N)*(num 4*V) := by ipra_ring
  le_congr (mul_assoc _ _ _)
    ((congrAp2 powF (.eqRefl j) base).eqTrans
      ((pw_mul_bases _ _ _).eqTrans (congrMul (pw_mul_bases _ _ _) (.eqRefl _)))).eqSymm
    (mul_le_mul_right (pw (num 4*V) j)
      (Common.mul_le_mul (cap_below_power A W)
        (le_trans (HarmonicLambda.fact_le_pow j) (pw_le_pw j (center_le_scale M A W large)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalCaps
