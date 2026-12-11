import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeProgressionSum

/-! A cancellation radius for arbitrary finite prefixes and intervals
of the actual sampled twist. Only the prime is charged at its square
root scale, with a linear factor for the inducing conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePrefixRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open CharacterRootPhaseCutoffs (subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalFubini (columnFirst)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaNativeProgression (body data subst_data body_at)
open TwistThetaNativeProgressionSum (column_bound)
open TwistThetaPrimePrefixRadius (radius)
open TwistThetaResidueClasses (latticeBody finite_sum_by_class)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (q d : PTm n) := q*(num 4*radius d+two)

ipra_subst radius [TwistCharacterPowerBound.dyadicExponent, isqrt]
ipra_subst cap [subst_radius]

theorem full_blocks (q o d c K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (sum body (q*K) (data q o d c)) (q*(num 4*radius d)) one := by
  refine bound_congr (finite_sum_by_class body q K (data q o d c)).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold columnFirst
  ipra_qsum_bound [_hr] with [hq, ho, hd, odd, late]
    using [subst_data, subst_count, subst_radius, AnalyticNumberTheory.Fermat.subst_prime, par,
      phaseClock, subst_phasePrecisionFloor]
  ipra_scope r sh Δ shifting [q, o, d, c, K]
  have cop' : Δ ⊢[PRAAx] gcd q' d' ≐ one := by
    simpa only [q', d', sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      one, PTm.subst_succ, PTm.subst_zero] using (cop.shift.wk : Δ ⊢[PRAAx] Fm.shift (gcd q d ≐ one))
  exact column_bound q' o' d' c' r K' hq ho hd odd cop' late

private theorem short_block (q o d c a N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (sum (offB body) N (pairT a (data q o d c))) (N*two) one := by
  ipra_qsum_bound [_hi] with [hq, ho, late] using [subst_data, subst_count, phaseClock, subst_phasePrecisionFloor]
  ipra_scope i sh Δ shifting [q, o, d, c, a]
  exact bound_congr (body_at q' o' d' c' (a'+i)).eqSymm (.eqRefl _) (.eqRefl _)
    (TwistThetaNativeDirichletProduct.twist_bound q' o' d' c' _ zero (Common.pos_of_one_le hq) ho late)

theorem prefix_bound (q o d c N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (sum body N (data q o d c)) (cap q d) one := by
  ipra_rcases dm (Common.pos_of_one_le hq) N as ⟨split, small⟩
  let a := q*quo N q
  have read := (sum_index_congr body split (.eqRefl (data q o d c))).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split body a (rem N q) (data q o d c))
  have main := full_blocks q o d c (quo N q) hq ho hd odd cop late
  have tail := bounded_radius_mono_same (le_refl one) (mul_le_mul_right two (le_of_lt small))
    (short_block q o d c a (rem N q) hq ho late)
  exact bound_congr read.eqSymm (by unfold cap; ipra_ring) (.eqRefl _) (bounded_sum_one main tail)

theorem interval_bound (q o d c a N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (sum (offB body) N (pairT a (data q o d c))) (two*cap q d) one := by
  have endSum := prefix_bound q o d c (a+N) hq ho hd odd cop late
  have startSum := prefix_bound q o d c a hq ho hd odd cop late
  have read := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body a N (data q o d c))
    (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  exact bound_congr read (by ipra_ring) (.eqRefl _) (bounded_difference_one endSum startSum)

#print axioms full_blocks
#print axioms prefix_bound
#print axioms interval_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePrefixRadius
