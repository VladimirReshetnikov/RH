import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-!
# Finite sums against a majorant of nonnegative reals: scaled rows and distances

Notation of `GaussianPositiveRadiusFiniteSum`: `boundBy z r` says that `r` is a nonnegative real
(a Gaussian rational on the real axis with a nonnegative numerator) and `|z| ≤ r`;
`rowBounds f g N x y` says `boundBy (f_i(x)) (g_i(y))` for every `i < N`, and
`sum_bound` gives `boundBy (Σ_{i<N} f_i(x)) (Σ_{i<N} g_i(y))`. The comparator of a row is the
row's own nonnegative real, not one bound shared by all rows: the sum of the comparators (the
mass) replaces the product of the number of rows and the largest row.

## Results

* `scaled_bound`: `boundBy w r` and `|μ| ≤ C/D` give `boundBy (w·μ) ((C/D)·r)`
  (`C/D` is `GaussianDominantPairAlgebra.radiusPoint C D`);
* `rowDistances f g m N x y z`: for every `i < N`, `boundBy (f_i(x) − g_i(y)) (m_i(z))`;
* `sum_distance_bound`: `rowDistances f g m N x y z` gives
  `boundBy (Σ_{i<N} f_i(x) − Σ_{i<N} g_i(y)) (Σ_{i<N} m_i(z))`: the distance of two finite sums is
  at most the sum of the comparators of the distances of the terms. It is the counterpart of
  `GaussianRationalRiemannRefinement.sum_distance`, which has one radius `A/D` for every term and
  concludes `N·A/D`.

Not proved here: nothing is assumed. The comparators are kept as terms (no common denominator is
cleared); the passage to a bound `A/B` in the format `GaussianRationalMetric.bounded` needs the
value of the sum of the comparators and is not in this module.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPositiveRadiusSumDistance

open_ipra
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy bound_congr add_bound multiply_bound zero_bound
  from_representation)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One row scaled by a bounded factor -/

/-- `boundBy w r` and `|μ| ≤ C/D` give `boundBy (w·μ) ((C/D)·r)`. -/
theorem scaled_bound (w μ r C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] boundBy w r) (hμ : Γ ⊢[PRAAx] bounded μ C D) :
    Γ ⊢[PRAAx] boundBy (qmul w μ) (qmul (radiusPoint C D) r) :=
  bound_congr (qmul_commutative μ w) (.eqRefl _)
    (multiply_bound _ _ _ _
      (from_representation μ (radiusPoint C D) C D hD (actual_positive_fraction C D hD)
        (radius_real_representation C D hD) hμ) hw)

/-! ### The distance of two finite sums -/

/-- For every `i < N`: `m_i(z)` is a nonnegative real and `|f_i(x) − g_i(y)| ≤ m_i(z)`. -/
def rowDistances (f g m : PTm 2) (N x y z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    boundBy (qsub (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))
      (inst2 m (var 0) (Syn.shift z)))

ipra_subst rowDistances [Syn.subst_shift, Syn.shift_subst]

theorem row_distance_at (f g m : PTm 2) (N x y z k : PTm n)
    (h : Γ ⊢[PRAAx] rowDistances f g m N x y z) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] boundBy (qsub (inst2 f k x) (inst2 g k y)) (inst2 m k z) := by
  have use : Γ ⊢[PRAAx] lt k N ⟶ boundBy (qsub (inst2 f k x) (inst2 g k y)) (inst2 m k z) := by
    simpa [rowDistances] using h.allE k
  exact .impE use hk

private def sumLaw (f g m : PTm 2) (N x y z k : PTm n) : Fm PTm n :=
  le k N ⟶ boundBy (qsub (sum f k x) (sum g k y)) (sum m k z)

@[simp] private theorem subst_sumLaw {l : ℕ} (σ : Fin n → PTm l) (f g m : PTm 2) (N x y z k : PTm n) :
    (sumLaw f g m N x y z k).subst σ =
      sumLaw f g m (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) (Syn.subst σ k) := by
  simp [sumLaw]

/-- **The distance of two finite sums is at most the sum of the comparators of the terms.** -/
theorem sum_distance_bound (f g m : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] rowDistances f g m N x y z) :
    Γ ⊢[PRAAx] boundBy (qsub (sum f N x) (sum g N y)) (sum m N z) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      rowDistances f g m (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift z) := by
    simpa [Fm.shift,Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all
      (sumLaw f g m (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift z) (var 0)) := by
    refine PRA.qfInd _ (by simp [sumLaw,boundBy,positive,RationalGaussianEmbedding.axis,
      RationalArgmin.rationalEq,GaussianPositiveRealArithmetic.sign,GaussianRationalMetric.bounded,
      RationalArgmin.rationalLE,Fm.QF,le_QF]) ?_ ?_
    · simp only [subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact .impI (bound_congr
        ((GaussianCoefficientNormOrder.qsub_self qzero).eqSymm.eqTrans
          (qsub_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (GaussianRationalFiniteSum.sum_zero g y).eqSymm))
        (GaussianRationalFiniteSum.sum_zero m z).eqSymm zero_bound)
    · simp only [subst_sumLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI (bound_congr
        ((GaussianNameArithmetic.sum_difference _ _ _ _).eqSymm.eqTrans
          (qsub_congr (GaussianRationalFiniteSum.sum_succ f _ _).eqSymm (GaussianRationalFiniteSum.sum_succ g _ _).eqSymm))
        (GaussianRationalFiniteSum.sum_succ m _ _).eqSymm (add_bound _ _ _ _ ?_ ?_))
      · exact .impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)
      · exact row_distance_at f g m _ _ _ _ _ hs.wk.wk Prf.hyp0
  have final : Γ ⊢[PRAAx] sumLaw f g m N x y z N := by
    simpa only [subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  exact .impE final (le_refl N)

#print axioms scaled_bound
#print axioms sum_distance_bound

end LeanProofs.IPRA.Analysis.GaussianPositiveRadiusSumDistance
