import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionWeights

/-!
# The receiver of the report side at one degree

The closed judgment `[] ⊢ RiemannIPRA.GRH` is obtained in the library by a chain of receivers
(`grh_of_signed_bounds`, `grh_of_sieve_conductor_ratio_bounds`,
`LiteralRatioBudget.grh_of_large_comparator_ratios`,
`ComparatorDyadicWeights.grh_of_comparator_floor_gap`,
`ComparatorProgressionWeights.grh_of_comparator_progression_gaps`). Each of them is stated with
empty context for the two bound variables `d₀ = var 1` (degree offset) and `t = var 0` (cutoff
offset) of the sentence, and ends with the two universal introductions. This module states the same
chain before the introductions: for arbitrary terms `d`, `t` over an arbitrary context `Γ`, with
the conclusion

  `Γ ⊢ excess(d, 0, 0, 1, t) = 0`,

the matrix of `RiemannIPRA.GRH` at `(d, t)` and of `RiemannIPRA.RH` at `(0, t)`. The proofs are the
proofs of the receivers, with `var 1`, `var 0` replaced by `d`, `t`; the lemmas they use were
already stated for arbitrary terms.

Notation: `m = d + 1` (`degreeTm d`), `n = t + 100` (`cutoffTm t`), `h = isqrt n`,
`A = budgetTm d t` the allowance, `b = 1 + blog (2n)`.

* `rangeGuards d t`: `n > (500 (m+1)³)²` and `n > 361 (m+1)⁷ b⁴`, the two ranges in which the
  elementary estimates do not settle the matrix. At `(var 1, var 0)` this is
  `largeRange ⋏ sieveLargeRange` (`rangeGuards_eq`).
* `precision d t = 1 + 2 m (K(n) + K(2n))`, `K = retainedCount`: the dyadic precision of the
  comparator weights. At `(var 1, var 0)` it is `comparatorWeightPrecision` (`precision_eq`).
* `floorAllowance d t = 45501 (isqrt n + 1) b² · precision d t`: the allowance of one divisor
  column. At `(var 1, var 0)` it is `progressionFloorAllowance (var 0)` (`floorAllowance_eq`).

Proved, each for arbitrary `d`, `t`, `Γ`:

* `excess_zero_of_signed`: the matrix from the two signed bounds
  `b(A_m(2n)) ≤ 2 b(A_m(n)) + h A`, `2 b(A_m(n)) ≤ b(A_m(2n)) + h A`;
* `signed_of_guarded_ratios`: the signed bounds from the two ratio bounds of the prime products,
  derived under `rangeGuards d t`;
* `ratios_of_comparator`, `comparator_ratios_of_weight_gap`, `weight_gap_of_floor_gap`: the ratio
  bounds from the two ratios of the cutoff comparator, these from the comparison of its dyadic
  weight tables, and that from the comparison of the lower tables with a two-unit reserve;
* `floor_gap_of_divisor_gaps`: the last comparison from the signed two-cutoff comparison
  `progressionFloorGap` of every divisor column `q ∣ m`, with the allowance `floorAllowance d t`;
* `excess_zero_of_divisor_gaps`: the composition. The matrix at `(d, t)` follows from the divisor
  columns of `m = d + 1` alone, derived under `rangeGuards d t`.

Not proved: the comparison of the divisor columns. It is the hypothesis `h` of
`excess_zero_of_divisor_gaps`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointCore

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_le)
open LiteralRatioAlgebra (packet_product_envelope compare_envelopes transfer_raw_ratios)
open LiteralRatioBudget (comparatorAt comparatorPrice comparator_envelope comparator_and_tail_price)
open ComparatorDyadicWeights (comparatorWeight comparator_weight_bounds comparator_weight_rounding
  comparatorWeightPrecision)
open ComparatorProgressionWeights (progressionFloorGap comparator_floor_gap_of_divisors
  progressionFloorAllowance)
open PrimePowerCutoffTable (retainedCount)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ### The terms and formulas of the chain at `(d, t)` -/

/-- The two ranges of the cutoff above which the elementary estimates do not settle the matrix. -/
abbrev rangeGuards (d t : PTm k) : Fm PTm k :=
  lt (wideK (degreeTm d) * wideK (degreeTm d)) (cutoffTm t) ⋏
    lt (sieveConductorCutoff (degreeTm d) (cutoffTm t)) (cutoffTm t)

theorem rangeGuards_eq :
    rangeGuards (var 1 : PTm 2) (var 0) = (largeRange ⋏ sieveLargeRange) := rfl

/-- The price `isqrt n · A` of the sentence. -/
abbrev price (d t : PTm k) : PTm k := isqrt (cutoffTm t) * budgetTm d t

/-- The compiled prime product `A_m(X)` at `(H, u, v) = (0, 0, 1)`. -/
abbrev productAt (d X : PTm k) : PTm k :=
  app Riemann.RiemannIPRA.primeProduct (five (degreeTm d) zero zero (succ zero) X)

/-- The two signed bounds on the binary logarithms of the prime products. -/
abbrev signedBounds (d t : PTm k) : Fm PTm k :=
  le (hiTm d t) ((loTm d t + loTm d t) + price d t) ⋏
    le (loTm d t + loTm d t) (hiTm d t + price d t)

/-- The two ratio bounds between the prime products at `n` and `2n`. -/
abbrev ratioBounds (d t : PTm k) : Fm PTm k :=
  let A := productAt d (cutoffTm t)
  let B := productAt d (num 2 * cutoffTm t)
  le (num 2 * B) ((A * A) * pw (num 2) (price d t)) ⋏ le (A * A) (B * pw (num 2) (price d t))

/-- The two ratio bounds between the cutoff comparators at `n` and `2n`. -/
abbrev comparatorRatios (d t : PTm k) : Fm PTm k :=
  let m := degreeTm d
  let y := cutoffTm t
  let A := comparatorAt m y
  let B := comparatorAt m (num 2*y)
  le (num 2*B) ((A*A)*pw (num 2) (comparatorPrice d t)) ⋏
    le (A*A) (B*pw (num 2) (comparatorPrice d t))

/-- The two signed comparisons of the dyadic weight tables of the comparator at the scale `D`. -/
abbrev weightGap (D d t : PTm k) : Fm PTm k :=
  let m := degreeTm d
  let y := cutoffTm t
  let r := comparatorPrice d t
  let lo₁ := comparatorWeight false D m y
  let up₁ := comparatorWeight true D m y
  let lo₂ := comparatorWeight false D m (num 2*y)
  let up₂ := comparatorWeight true D m (num 2*y)
  le (D+up₂) (lo₁+lo₁+r*D) ⋏ le (up₁+up₁) (lo₂+r*D)

/-- The dyadic precision that pays the rounding of the weight tables at both cutoffs. -/
def precision (d t : PTm k) : PTm k :=
  succ (num 2*degreeTm d*(retainedCount (cutoffTm t)+retainedCount (num 2*cutoffTm t)))

theorem precision_eq : precision (var 1 : PTm 2) (var 0) = comparatorWeightPrecision := rfl

/-- The two signed comparisons of the lower weight tables, with a two-unit reserve in the price. -/
abbrev floorGap (d t : PTm k) : Fm PTm k :=
  let m := degreeTm d
  let y := cutoffTm t
  let D := precision d t
  let r := monus (comparatorPrice d t) (num 2)
  let a := comparatorWeight false D m y
  let b := comparatorWeight false D m (num 2*y)
  le b (a+a+r*D) ⋏ le (a+a) (b+r*D)

/-- The allowance of one divisor column. -/
def floorAllowance (d t : PTm k) : PTm k :=
  let y := cutoffTm t
  let b := succ (blog (num 2*y))
  num 45501*succ (isqrt y)*(b*b)*precision d t

theorem floorAllowance_eq :
    floorAllowance (var 1 : PTm 2) (var 0) = progressionFloorAllowance (var 0) := rfl

/-! ### From the signed bounds to the matrix -/

/-- **The matrix from the two signed bounds.** -/
theorem excess_zero_of_signed (d t : PTm k) (h : Γ ⊢[PRAAx] signedBounds d t) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five d zero zero (succ zero) t) ≐ zero :=
  (readExcess d t).eqTrans (excess_zero_of_gap (absd_le h.andE₁ h.andE₂) (isqrt_le _))

/-- The ratio bounds give the signed bounds: the two floors of the binary logarithm are absorbed. -/
theorem signed_of_ratios (d t : PTm k) (h : Γ ⊢[PRAAx] ratioBounds d t) :
    Γ ⊢[PRAAx] signedBounds d t :=
  .andI
    (le_congr (readLogProduct _ _).eqSymm
      (congrAdd (congrAdd (readLogProduct _ _) (readLogProduct _ _)) (.eqRefl _)).eqSymm
      (bits_forward h.andE₁))
    (le_congr (congrAdd (readLogProduct _ _) (readLogProduct _ _)).eqSymm
      (congrAdd (readLogProduct _ _) (.eqRefl _)).eqSymm (bits_backward h.andE₂))

/-- **The signed bounds from the ratio bounds in the analytic range.** Below either cutoff the
elementary estimates give the signed bounds. -/
theorem signed_of_guarded_ratios (d t : PTm k)
    (h : (rangeGuards d t :: Γ) ⊢[PRAAx] ratioBounds d t) : Γ ⊢[PRAAx] signedBounds d t := by
  let n := cutoffTm t
  let m := degreeTm d
  refine .orE (lt_or_le (wideK m * wideK m) n) ?_ ?_
  · refine .orE (lt_or_le (sieveConductorCutoff m n) n) ?_
      (sieve_conductor_signed_bounds d t Prf.hyp0)
    have ranges : (lt (sieveConductorCutoff m n) n :: lt (wideK m * wideK m) n :: Γ) ⊢[PRAAx]
        rangeGuards d t := .andI Prf.hyp1 Prf.hyp0
    exact signed_of_ratios d t (.impE (Prf.impI h).wk.wk ranges)
  · exact .andI (wide_forward degree_bound_closed d t Prf.hyp0)
      (wide_backward degree_bound_closed d t Prf.hyp0)

/-! ### From the comparator to the prime products -/

/-- The ratio bounds of the prime products from those of the cutoff comparator: the envelopes of
both products and the price of the two higher layers are derived in iPRA. -/
theorem ratios_of_comparator (d t : PTm k) (h : Γ ⊢[PRAAx] comparatorRatios d t) :
    Γ ⊢[PRAAx] ratioBounds d t := by
  let m := degreeTm d
  let y := cutoffTm t
  have hm : Γ ⊢[PRAAx] le one m := degree_one_le _
  have lo := comparator_envelope m y hm (cutoff_two_le _)
  have hi := comparator_envelope m (num 2*y) hm (double_cutoff_two_le _)
  have a := compare_envelopes (packet_product_envelope m y hm (cutoff_two_le _)) lo
  have b := compare_envelopes (packet_product_envelope m (num 2*y) hm (double_cutoff_two_le _)) hi
  have ratios := transfer_raw_ratios a b h.andE₁ h.andE₂
  have cap := pw_le_pw_exp (le_one_two (Γ := Γ)) (comparator_and_tail_price d t)
  exact .andI (le_trans ratios.andE₁ (mul_le_mul_left _ cap))
    (le_trans ratios.andE₂ (mul_le_mul_left _ cap))

/-- The ratio bounds of the comparator from the comparison of its weight tables at a positive
dyadic scale. -/
theorem comparator_ratios_of_weight_gap (D d t : PTm k) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] weightGap D d t) : Γ ⊢[PRAAx] comparatorRatios d t := by
  let m := degreeTm d
  let y := cutoffTm t
  let A := comparatorAt m y
  let B := comparatorAt m (num 2*y)
  have lo := comparator_weight_bounds (Γ := Γ) D m y
  have hi := comparator_weight_bounds (Γ := Γ) D m (num 2*y)
  have square := (pw_mul_bases (Γ := Γ) A A D).eqSymm
  have twice := le_congr (pw_mul_bases (Γ := Γ) (num 2) B D).eqSymm (pw_add _ _ _).eqSymm
    (mul_le_mul_left (pw (num 2) D) hi.andE₂)
  have lower := le_congr (pw_add _ _ _).eqSymm square (Common.mul_le_mul lo.andE₁ lo.andE₁)
  have upper := le_congr square (pw_add _ _ _).eqSymm (Common.mul_le_mul lo.andE₂ lo.andE₂)
  exact .andI (ratio_of_weight_bounds hD twice lower h.andE₁)
    (ratio_of_weight_bounds hD upper hi.andE₁ h.andE₂)

/-- The comparison of the weight tables from the comparison of the lower tables: the two-unit
reserve pays the rounding at both cutoffs and the factor two of the forward ratio. -/
theorem weight_gap_of_floor_gap (d t : PTm k) (h : Γ ⊢[PRAAx] floorGap d t) :
    Γ ⊢[PRAAx] weightGap (precision d t) d t := by
  let m := degreeTm d
  let y := cutoffTm t
  let D := precision d t
  let Q : PTm k := comparatorPrice d t
  let r := monus Q (num 2)
  let L := retainedCount y
  let H := retainedCount (num 2*y)
  let lo := comparatorWeight false D m y
  let hi := comparatorWeight false D m (num 2*y)
  let loUp := comparatorWeight true D m y
  let hiUp := comparatorWeight true D m (num 2*y)
  have hm : Γ ⊢[PRAAx] le one m := degree_one_le _
  have q2 : Γ ⊢[PRAAx] le (num 2) Q := by
    unfold Q comparatorPrice
    exact le_add_left _ _
  have eq : Γ ⊢[PRAAx] Q ≐ r+num 2 := (eq_add_of_le q2).eqTrans (add_comm _ _)
  have hL : Γ ⊢[PRAAx] le (num 2*(L*m)) D := by
    change Γ ⊢[PRAAx] le (num 2*(L*m)) (succ (num 2*m*(L+H)))
    ipra_le 1 + 2 * 𝔞 m * 𝔞 H
  have hH : Γ ⊢[PRAAx] le (H*m) D := by
    change Γ ⊢[PRAAx] le (H*m) (succ (num 2*m*(L+H)))
    ipra_le 1 + 2 * 𝔞 m * 𝔞 L + 𝔞 m * 𝔞 H
  have cLo : Γ ⊢[PRAAx] le loUp (lo+L*m) := comparator_weight_rounding D m y hm
  have cHi : Γ ⊢[PRAAx] le hiUp (hi+H*m) := comparator_weight_rounding D m (num 2*y) hm
  have forward : Γ ⊢[PRAAx] le (D+hiUp) (lo+lo+(r+num 2)*D) := by
    have hf : Γ ⊢[PRAAx] le hi (lo+lo+r*D) := h.andE₁
    ipra_le sl hf + sl cHi + sl hH
  have backward : Γ ⊢[PRAAx] le (loUp+loUp) (hi+(r+num 2)*D) := by
    have hb : Γ ⊢[PRAAx] le (lo+lo) (hi+r*D) := h.andE₂
    ipra_le sl hb + 2 * sl cLo + sl hL + 𝔞 D
  exact .andI
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul eq.eqSymm (.eqRefl _))) forward)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul eq.eqSymm (.eqRefl _))) backward)

/-! ### From the divisor columns to the comparator -/

/-- The comparison of the lower weight tables from the signed two-cutoff comparison of every
divisor column: the totient weights sum to the degree, which the price contains. -/
theorem floor_gap_of_divisor_gaps (d t : PTm k)
    (h : Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift (degreeTm d)) ⟶
      progressionFloorGap (Syn.shift (precision d t)) (Syn.shift (cutoffTm t)) (var 0)
        (Syn.shift (floorAllowance d t)))) :
    Γ ⊢[PRAAx] floorGap d t := by
  let m := degreeTm d
  let y := cutoffTm t
  let D := precision d t
  let B := monus (comparatorPrice d t) (num 2)*D
  let C := floorAllowance d t
  have hm : Γ ⊢[PRAAx] le one m := degree_one_le _
  have sums := comparator_floor_gap_of_divisors D m y C hm h
  let b := succ (blog (num 2*y))
  let R := num 45501*m*succ (isqrt y)*(b*b)
  have r0 : Γ ⊢[PRAAx] monus (comparatorPrice d t) (num 2) ≐ R :=
    (congrMonus (add_comm R (num 2)) (.eqRefl _)).eqTrans (add_monus' R (num 2))
  have bound : Γ ⊢[PRAAx] C*m ≐ R*D := by
    dsimp only [C,R,D,m,b,y,floorAllowance]
    ipra_ring
  have cap : Γ ⊢[PRAAx] le (C*m) B :=
    le_congr bound.eqSymm (congrMul r0.eqSymm (.eqRefl _)) (le_refl _)
  exact .andI (le_trans sums.andE₁ (add_le_add_left _ cap))
    (le_trans sums.andE₂ (add_le_add_left _ cap))

/-! ### The composition -/

/-- **The matrix from the comparison of the lower weight tables in the analytic range.** -/
theorem excess_zero_of_floor_gap (d t : PTm k)
    (h : (rangeGuards d t :: Γ) ⊢[PRAAx] floorGap d t) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five d zero zero (succ zero) t) ≐ zero :=
  excess_zero_of_signed d t (signed_of_guarded_ratios d t (ratios_of_comparator d t
    (comparator_ratios_of_weight_gap (precision d t) d t (Common.one_le_succ _)
      (weight_gap_of_floor_gap d t h))))

/-- **The matrix at `(d, t)` from the divisor columns of `d + 1`.** In the analytic range, the
signed two-cutoff comparison of every divisor column of the degree `d + 1` gives
`excess(d, 0, 0, 1, t) = 0`. -/
theorem excess_zero_of_divisor_gaps (d t : PTm k)
    (h : (rangeGuards d t :: Γ) ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift (degreeTm d)) ⟶
      progressionFloorGap (Syn.shift (precision d t)) (Syn.shift (cutoffTm t)) (var 0)
        (Syn.shift (floorAllowance d t)))) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five d zero zero (succ zero) t) ≐ zero :=
  excess_zero_of_floor_gap d t (floor_gap_of_divisor_gaps d t h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointCore
