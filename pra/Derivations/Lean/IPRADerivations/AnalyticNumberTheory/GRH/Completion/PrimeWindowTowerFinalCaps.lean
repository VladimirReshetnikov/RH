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
open GaussianRationalHorner (positive_product)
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
  have c := le_trans (count_le q hq) hV
  have hV1 := le_trans hq hV
  have cube : Γ ⊢[PRAAx] le V (V*(V*V)) :=
    le_congr (Common.mul_one_right V) (.eqRefl _)
      (mul_le_mul_left V (positive_product _ _ hV1 hV1))
  unfold tailCap
  ipra_le sl c*(576*𝔞 V*𝔞 V+3582)+3583*sl cube+841*𝔞 (V*(V*V))+sl hV1

/-- **The constant on the rest of the circle.** -/
theorem shallow_cap_le (M e A₀ J N V B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hq : Γ ⊢[PRAAx] le one (pw M e)) (hV : Γ ⊢[PRAAx] le (pw M e) V)
    (hB : Γ ⊢[PRAAx] le B V) (hNV : Γ ⊢[PRAAx] le (N*N) V)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (large : Γ ⊢[PRAAx] le (towerThreshold M A₀ J) N) :
    Γ ⊢[PRAAx] le (shallowCap M e J N B) (num 5000*(V*(V*V))) := by
  let C := V*(V*V)
  have disk := disk_cap_le M A₀ e J N V hq hV level large
  have c := le_trans (count_le (pw M e) hq) hV
  have hV1 := le_trans hq hV
  have hVV := positive_product _ _ hV1 hV1
  have small : Γ ⊢[PRAAx] le V C :=
    le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hVV)
  have square : Γ ⊢[PRAAx] le (V*V) C :=
    mul_le_mul_left V (le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hV1))
  have unitV : Γ ⊢[PRAAx] le one C := le_trans hV1 small
  have hNN : Γ ⊢[PRAAx] le N V :=
    le_trans (le_congr (Common.mul_one_right N) (.eqRefl _) (mul_le_mul_left N hN)) hNV
  have diskC : Γ ⊢[PRAAx] le (diskCap M e J N) (num 4*C) := by
    have s : Γ ⊢[PRAAx] le (V*(two*(N*N))+two*N) (num 4*C) := by
      ipra_le 2*𝔞 V*sl hNV+2*sl hNN+2*sl square+2*sl small
    exact le_trans disk s
  have headC : Γ ⊢[PRAAx] le (headCap (pw M e) B) (num 4*C) := by
    have b : Γ ⊢[PRAAx] le (B*succ (count (pw M e))) (V*V) := Common.mul_le_mul hB c
    have t : Γ ⊢[PRAAx] le (one+B) (two*V) := by ipra_le sl hV1+sl hB
    exact le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
      (Common.mul_le_mul (mul_le_mul_left two b) t)
  change Γ ⊢[PRAAx] le ((one+diskCap M e J N)*two+headCap (pw M e) B) (num 5000*C)
  ipra_le 2*sl diskC+sl headC+2*sl unitV+4986*𝔞 C

/-- `A' + 3 ≤ (11·N)^j`. -/
theorem cap_below_power (A W : PTm n) :
    Γ ⊢[PRAAx] le ((one+contourCap A W)+two) (pw (num 11*scale W) (centerIndex A)) := by
  let N := scale W
  let V := bulk A W
  let C := V*(V*V)
  have hN : Γ ⊢[PRAAx] le one N := scale_positive W
  have hV : Γ ⊢[PRAAx] le one V := bulk_positive A W
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ hV (positive_product _ _ hV hV)
  have cube : Γ ⊢[PRAAx] pw N (num 3*levelExponent A) ≐ C := by
    have s : Γ ⊢[PRAAx] (num 3*levelExponent A : PTm n) ≐
        levelExponent A+(levelExponent A+levelExponent A) := by ipra_ring
    exact (congrAp2 powF s (.eqRefl N)).eqTrans
      ((pw_add _ _ _).eqTrans (congrMul (.eqRefl _) (pw_add _ _ _)))
  have wide : Γ ⊢[PRAAx] le N (num 11*N) := by ipra_le 10*𝔞 N
  have eleven : Γ ⊢[PRAAx] le (num 11) (num 11*N) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 11) hN)
  have first : Γ ⊢[PRAAx] le C (pw (num 11*N) (num 3*levelExponent A)) :=
    le_congr cube (.eqRefl _) (pw_le_pw _ wide)
  have second : Γ ⊢[PRAAx] le (num 14641) (pw (num 11*N) (num 4)) :=
    le_congr (pw_numeral 11 4) (.eqRefl _) (pw_le_pw (num 4) eleven)
  have product : Γ ⊢[PRAAx] le (C*num 14641) (pw (num 11*N) (centerIndex A)) :=
    le_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Common.mul_le_mul first second)
  have pay : Γ ⊢[PRAAx] le ((one+num 5000*C)+two) (C*num 14641) := by
    ipra_le 3*sl hC+9638*𝔞 C
  exact le_trans pay product

/-- **The kernel at the centre is larger than the constant of the contour argument.** -/
theorem center_large (M A W : PTm n) (large : Γ ⊢[PRAAx] le (threshold M A) W) :
    Γ ⊢[PRAAx]
      le (((one+contourCap A W)+two)*(fact (centerIndex A)*pw (num 4*bulk A W) (centerIndex A)))
        (pw (bulk A W*(two*(num 22*(scale W*scale W)))) (centerIndex A)) := by
  let N := scale W
  let V := bulk A W
  let j := centerIndex A
  have hj : Γ ⊢[PRAAx] le j N := center_le_scale M A W large
  have factorial : Γ ⊢[PRAAx] le (fact j) (pw N j) :=
    le_trans (HarmonicLambda.fact_le_pow j) (pw_le_pw j hj)
  have base : Γ ⊢[PRAAx] V*(two*(num 22*(N*N))) ≐ ((num 11*N)*N)*(num 4*V) := by ipra_ring
  have split : Γ ⊢[PRAAx] pw (V*(two*(num 22*(N*N)))) j ≐
      (pw (num 11*N) j*pw N j)*pw (num 4*V) j :=
    (congrAp2 powF (.eqRefl j) base).eqTrans
      ((pw_mul_bases _ _ _).eqTrans (congrMul (pw_mul_bases _ _ _) (.eqRefl _)))
  have h := mul_le_mul_right (pw (num 4*V) j)
    (Common.mul_le_mul (cap_below_power A W) factorial)
  exact le_congr (mul_assoc _ _ _) split.eqSymm h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalCaps
