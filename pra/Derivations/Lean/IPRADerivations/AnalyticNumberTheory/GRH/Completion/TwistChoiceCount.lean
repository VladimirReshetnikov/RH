import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.Core.OrderTactics

/-!
# The schedule and the counting step of the second report on the effective twist choice

Source: `pra/docs/reports/external_research_2026-12-10/effective_twist_b/effective_twist_choice.tex`
(Definition 1.1 and the display "A fully arithmetic form of the counting step"). The report fixes,
for a modulus `q`, a gap parameter `k = 18·b` (`1/b ≤ β − 1/2`) and a height `h`,

    `C_k = 36k(1+2k)²`,  `g = 8 + 5h²`,  `A₀ = 12·C_k·q²·k`,  `ℓ = q⁴ + q + 2A₀ + g + 50`,
    `W = 2^ℓ`,  `D = q^(2k−1)·W^(2k)`,  `R = (q·W)²`,  `B = 4·2^(2q+g+1)·(R + 3)`,

and selects the twist among the primes `d ≤ D` of a class by comparing two counts: `P`, the number
of primes of the class up to `D`, and `Z`, the number of those that are marked by a detector.

Programs: `meanConst`, `gammaExponent`, `slack`, `widthExponent`, `width`, `primeBound`,
`detectorBound`, `marginDen` (the eight displayed quantities).

Results (arbitrary terms, arbitrary context):

* `dominance`: `A₀·(q + ℓ) < W`, i.e. `12·C_k·q²·k·(q + ℓ) < 2^ℓ`, for all `q`, `k`, `h` (no
  hypothesis). This is the strict comparison (3) of the report's counting step.
* `count_gap`: for arbitrary terms `q k C ℓ W D P Z`: from `1 ≤ D`,
  `D ≤ 4qk(q+ℓ)·P` (the supply of primes), `W·Z ≤ 3qC·D` (the count of marked candidates) and
  `12·C·q²·k·(q+ℓ) < W`: `Z < P`.
* `schedule_gap`: `count_gap` at the schedule, with the third hypothesis discharged by `dominance`.
* `detector_guard`: `50·2^(2g) ≤ R` for `q ≥ 1` (the condition `25/R ≤ 2^(−2g−1)` of the report's
  Corollary 4.3).
* `supply_threshold`: `2^(q⁴+40) ≤ W` (the range of the report's Lemma 5.1).

Not proved here: everything else. `P` and `Z` are arbitrary terms: no counting program, no
detector, no table test and no prime are defined; the two inequalities `supply` and `marked` are
hypotheses (in the report they are the open obligations "quantitative prime supply" and "finite
quadratic-family moment"); the passage from `Z < P` to a candidate that is not marked (a pigeonhole
over the bounded sum) and from there to the table test (the report's "finite detector/table
bridge") are not stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistChoiceCount

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The schedule -/

/-- `C_k = 36k(1+2k)²`: the constant of the first moment of the detector. -/
def meanConst (k : PTm n) : PTm n := num 36*k*((one+two*k)*(one+two*k))

/-- `g = 8 + 5h²`: the exponent of the lower bound `2^(−g)` of the Gamma factor at heights `≤ h`. -/
def gammaExponent (h : PTm n) : PTm n := num 8+num 5*(h*h)

/-- `A₀ = 12·C_k·q²·k`. -/
def slack (q k : PTm n) : PTm n := num 12*meanConst k*(q*q)*k

/-- `ℓ = q⁴ + q + 2A₀ + g + 50`. -/
def widthExponent (q k h : PTm n) : PTm n :=
  q*q*(q*q)+q+two*slack q k+gammaExponent h+num 50

/-- `W = 2^ℓ`. -/
def width (q k h : PTm n) : PTm n := pw two (widthExponent q k h)

/-- `D = q^(2k−1)·W^(2k)`: the bound of the search for the twist. -/
def primeBound (q k h : PTm n) : PTm n := pw q (pred (two*k))*pw (width q k h) (two*k)

/-- `R = (q·W)²`: the threshold of the detector. -/
def detectorBound (q k h : PTm n) : PTm n := (q*width q k h)*(q*width q k h)

/-- `B = 4·2^(2q+g+1)·(R + 3)`: the denominator of the margin of the rows. -/
def marginDen (q k h : PTm n) : PTm n :=
  num 4*(pw two (two*q+gammaExponent h+one)*(detectorBound q k h+num 3))

/-! ### Powers of two -/

theorem two_pow_positive (s : PTm n) : Γ ⊢[PRAAx] le one (pw two s) :=
  le_trans (Common.one_le_succ s) (RationalClosure.succ_le_two_pow s)

/-- `2(s+1) ≤ 2^(s+1)`. -/
theorem double_le_pow (s : PTm n) : Γ ⊢[PRAAx] le (two*succ s) (pw two (succ s)) :=
  le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ two s).eqSymm)
    (mul_le_mul_left two (RationalClosure.succ_le_two_pow s))

/-- `A·x < 2^(A+s+1)` for `x ≤ 2(s+1)`. -/
theorem prod_lt_pow (A x s : PTm n) (hx : Γ ⊢[PRAAx] le x (two*succ s)) :
    Γ ⊢[PRAAx] lt (A*x) (pw two (A+succ s)) :=
  lt_of_le_of_lt (mul_le_mul_left A (le_trans hx (double_le_pow s)))
    (lt_congr (.eqRefl _) (pw_add two A (succ s)).eqSymm
      (Order.mul_lt_mul_right (two_pow_positive (succ s)) (RationalClosure.succ_le_two_pow A)))

theorem two_pow_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] pw two a ≐ pw two b :=
  congrAp2 powF h (.eqRefl two)

/-- `50·2^(2g) ≤ (2^(g+(t+50)))²`. -/
theorem fifty_le (g t : PTm n) :
    Γ ⊢[PRAAx] le (num 50*pw two (two*g))
      (pw two (g+(t+num 50))*pw two (g+(t+num 50))) :=
  le_congr (.eqRefl _)
    ((mul_comm _ _).eqTrans ((pw_add two (two*g) (succ (two*t+num 99))).eqSymm.eqTrans
      ((two_pow_congr (by ipra_ring)).eqTrans (pw_add two (g+(t+num 50)) (g+(t+num 50))))))
    (mul_le_mul_right (pw two (two*g))
      (le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow (succ (two*t+num 99)))))

/-! ### The strict comparison of the schedule -/

/-- **`12·C_k·q²·k·(q + ℓ) < 2^ℓ`** for the schedule of the report. -/
theorem dominance (q k h : PTm n) :
    Γ ⊢[PRAAx] lt (slack q k*(q+widthExponent q k h)) (width q k h) :=
  lt_congr (.eqRefl _)
    (two_pow_congr (by unfold widthExponent; ipra_ring)).eqSymm
    (prod_lt_pow (slack q k) _ (slack q k+(q*q*(q*q)+q+gammaExponent h+num 49))
      (by unfold widthExponent; ipra_le!))

/-! ### The counting step -/

/-- **The counting step.** If the primes of the class up to `D` number `P` with
`D ≤ 4qk(q+ℓ)·P`, the marked ones number `Z` with `W·Z ≤ 3qC·D`, and `12·C·q²·k·(q+ℓ) < W`, then
`Z < P`. -/
theorem count_gap (q k C ℓ W D P Z : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (supply : Γ ⊢[PRAAx] le D (num 4*q*k*(q+ℓ)*P))
    (marked : Γ ⊢[PRAAx] le (W*Z) (num 3*q*C*D))
    (dom : Γ ⊢[PRAAx] lt (num 12*C*(q*q)*k*(q+ℓ)) W) :
    Γ ⊢[PRAAx] lt Z P := by
  refine .orE (lt_or_le Z P) Prf.hyp0 ?_
  have hPZ : (le P Z :: Γ) ⊢[PRAAx] le P Z := Prf.hyp0
  exact le_lt_absurd _ (show _ ⊢[PRAAx] le (W*D) (num 12*C*(q*q)*k*(q+ℓ)*D) from by
    ipra_le 𝔞 W * sl supply.wk + 4 * 𝔞 q * 𝔞 k * (𝔞 q + 𝔞 ℓ) * (sl marked.wk + 𝔞 W * sl hPZ))
    (Order.mul_lt_mul_right hD.wk dom.wk)

/-- **The counting step at the schedule of the report**: the strict comparison is `dominance`. -/
theorem schedule_gap (q k h D P Z : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (supply : Γ ⊢[PRAAx] le D (num 4*q*k*(q+widthExponent q k h)*P))
    (marked : Γ ⊢[PRAAx] le (width q k h*Z) (num 3*q*meanConst k*D)) :
    Γ ⊢[PRAAx] lt Z P :=
  count_gap q k (meanConst k) (widthExponent q k h) (width q k h) D P Z hD supply marked
    (dominance q k h)

/-! ### The two size conditions of the analytic argument -/

/-- **`50·2^(2g) ≤ R`**: the detector threshold is below the square of the Gamma floor. -/
theorem detector_guard (q k h : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 50*pw two (two*gammaExponent h)) (detectorBound q k h) :=
  let eW := two_pow_congr (a := gammaExponent h+((q*q*(q*q)+q+two*slack q k)+num 50))
    (b := widthExponent q k h) (by unfold widthExponent; ipra_ring)
  le_trans
    (le_congr (.eqRefl _) (congrMul eW eW)
      (fifty_le (gammaExponent h) (q*q*(q*q)+q+two*slack q k)))
    (by unfold detectorBound; change Γ ⊢[PRAAx] le (width q k h*width q k h) _; ipra_le 𝔞 (width q k h) * 𝔞 (width q k h) * (sl hq * (𝔞 q + 1)))

/-- **`2^(q⁴+40) ≤ W`**: the width is in the range of the lower count of primes. -/
theorem supply_threshold (q k h : PTm n) :
    Γ ⊢[PRAAx] le (pw two (q*q*(q*q)+num 40)) (width q k h) :=
  pw_le_pw_exp Common.one_le_two (by unfold widthExponent; ipra_le!)

#print axioms dominance
#print axioms count_gap
#print axioms schedule_gap
#print axioms detector_guard
#print axioms supply_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistChoiceCount
