import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterTest
import IPRADerivations.Analysis.Optimization.RationalArgmin

/-!
# The rightmost root of a list and the real sign test at a point to its right

The real sign test for clustered roots (`RealClusterTest.real_sign_cluster_roots`) separates only
the roots to the RIGHT of the point `x`. If `x` is to the right of the rightmost real part of the
list, there is no such root and no separation is needed. In the reference proof this is the choice
of the largest real point `a` where the continued function fails to be regular
(`Lib/Analytic/Landau.lean`, `IsPolar.landau`, lines 237–256: `a` is a least upper bound, so there
is no pole in `re s > a`), followed by real `x > a` near `a` (lines 194–199).

* `rightmost R K`: the index of the largest real part among `R_0, …, R_K`, a bounded search
  (`RationalArgmin.selected` on the keys `−re R_i`; the first index among equal real parts).
* `rightmost_bound`: `rightmost R K ≤ K`.
* `rightmost_point`: `re R_i ≤ re R_(rightmost R K)` for every `i ≤ K`.
* `order_of_difference_sign`: `re (x − r) ≥ 0` gives `re r ≤ re x` (the converse of
  `RealClusterSign.difference_sign`).
* `all_left_of_rightmost`: if `N ≤ K + 1` and `re R_(rightmost R K) ≤ re x`, then every root
  `R_i`, `i < N`, is to the left of `x` (`RealClusterDominance.allLeft`).
* `real_sign_rightmost`: the real sign test at such a point. For a list `Ru` with `K + 1` entries
  and `k = rightmost Ru K`: if `re (x − Ru_k) > 0`, `|im (x − Ru_k)| ≤ re (x − Ru_k)` and
  `2·G·re (x − Ru_k) ≤ 1`, a window value with nonnegative real part cannot agree with the model
  `C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))` under the budget `(ε + B)·cv + cu·Bt < cl·G·T`. No
  separation of untwisted roots occurs.

Not proved here: the search runs over the whole list, so the cone condition is asked of the
rightmost root of the whole list. If the list contains roots outside the region of interest with
larger real parts (for instance nonreal roots to the right), the list has to be restricted to the
region first, or `RealClusterTest.real_sign_cluster_roots` is used with the separation of those
roots. The three conditions on `x − Ru_k` are hypotheses here (`RealClusterPoint.point_conditions`
derives them for `x = re Ru_k + 1/(2G)` from `2·G·|im Ru_k| ≤ 1`), and so are the hypotheses of the
test on the window, the model, the twisted sum and the budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterRightmost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalLE_congr selected subst_selected)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive numerator sign_congr)
open RealSignTest (modelAt)
open RealClusterSign (numerator_value difference_sign)
open RealClusterCone (realPositive inCone realWithin sign_of_positive)
open RealClusterDominance (allLeft)
open RealClusterTest (real_sign_cluster_left)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The key of the root with index `var 0` of the list `var 1`: `−re R_i`. -/
def keyF : PR 2 := PTm.toPR (RationalArithmetic.negative (fstT (entry (var 1) (var 0))))

theorem key_at (R i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value keyF i R ≐ RationalArithmetic.negative (fstT (entry R i)) := by
  simpa only [RationalArgmin.value, keyF, ap2, RationalArithmetic.subst_negative, subst_fstT,
    subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    toPR_eq (Γ := Γ) (RationalArithmetic.negative (fstT (entry (var 1) (var 0))) : PTm 2) ![i, R]

/-- The index of the largest real part among `R_0, …, R_K`. -/
def rightmost (R K : PTm n) : PTm n := selected keyF K R

ipra_subst rightmost

/-- The search stays in the range. -/
theorem rightmost_bound (R K : PTm n) : Γ ⊢[PRAAx] le (rightmost R K) K :=
  RationalArgmin.selected_spec keyF K R

/-- **The rightmost real part**: `re R_i ≤ re R_(rightmost R K)` for every `i ≤ K`. -/
theorem rightmost_point (R K i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] rationalLE (fstT (entry R i)) (fstT (entry R (rightmost R K))) := by
  have m := rationalLE_congr (key_at R (rightmost R K)) (key_at R i)
    (RationalArgmin.selected_minimal keyF K i R hi)
  have mm := rationalLE_congr (RationalAlgebra.negative_involution _)
    (RationalAlgebra.negative_involution _) (RationalAlgebra.negative_antitone _ _ m)
  exact RationalArgmin.transitive
    (RationalArgmin.eq_le (RationalArithmetic.recode_equal (fstT (entry R i))).eqSymm)
    (RationalArgmin.transitive mm
      (RationalArgmin.eq_le (RationalArithmetic.recode_equal (fstT (entry R (rightmost R K))))))

/-- `re (x − r) ≥ 0` gives `re r ≤ re x`. -/
theorem order_of_difference_sign (x r : PTm n) (h : Γ ⊢[PRAAx] sign (fstT (qsub x r))) :
    Γ ⊢[PRAAx] rationalLE (fstT r) (fstT x) := by
  have e1 : Γ ⊢[PRAAx] fstT (qsub x r) ≐
      RationalArithmetic.add (fstT x) (fstT (qnegative r)) := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] fstT (qnegative r) ≐ RationalArithmetic.negative (fstT r) := fst_pair _ _
  have hs := sign_congr (e1.eqTrans (RationalAlgebra.add_congr (.eqRefl (fstT x)) e2)) h
  have rep := ZT.toZ_eq (RationalRepresentations.represents_add (Γ := Γ) (fstT x)
    (RationalArithmetic.negative (fstT r)) _ _ _ _
    (RationalRepresentations.represents_self (fstT x)) (RationalArithmetic.negative_value (fstT r)))
  have s := numerator_value _ hs
  apply RationalArgmin.of_zle
  apply PolynomialBisection.zle_scale_cancel
    (c := denominatorOf (RationalArithmetic.add (fstT x) (RationalArithmetic.negative (fstT r))))
    (RationalArgmin.denominator_positive _)
  refine zle_of_toZ (numerator (RationalArithmetic.add (fstT x)
    (RationalArithmetic.negative (fstT r))) * (denominatorOf (fstT x) * denominatorOf (fstT r))) ?_
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat] at rep ⊢
  ipra_simps
  linear_combination -rep - (𝔞 (denominatorOf (fstT x)) * 𝔞 (denominatorOf (fstT r))) * s

/-- **Every root is to the left of a point to the right of the rightmost root.** -/
theorem all_left_of_rightmost (R N K x : PTm n) (hN : Γ ⊢[PRAAx] le N (succ K))
    (hx : Γ ⊢[PRAAx] rationalLE (fstT (entry R (rightmost R K))) (fstT x)) :
    Γ ⊢[PRAAx] allLeft R N x := by
  have hNs : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift N) (succ (Syn.shift K)) := by
    simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ] using Order.shift_le hN
  have hxs : Γ.map Fm.shift ⊢[PRAAx] rationalLE
      (fstT (entry (Syn.shift R) (rightmost (Syn.shift R) (Syn.shift K)))) (fstT (Syn.shift x)) := by
    simpa only [Fm.shift, Syn.shift, RationalArgmin.subst_rationalLE, subst_fstT, subst_entry,
      subst_rightmost] using hx.shift
  refine .allI (.impI ?_)
  exact difference_sign (Syn.shift x) (entry (Syn.shift R) (var 0))
    (RationalArgmin.transitive (rightmost_point (Syn.shift R) (Syn.shift K) (var 0)
      (Order.le_of_lt_succ (lt_of_lt_of_le Prf.hyp0 hNs.wk))) hxs.wk)

/-- **The real sign test at a point to the right of the rightmost untwisted root.** `Ru` has
`K + 1` entries, `k = rightmost Ru K`; `re (x − Ru_k) > 0`, `|im (x − Ru_k)| ≤ re (x − Ru_k)` and
`2·G·re (x − Ru_k) ≤ 1`. No untwisted root is separated from `x`. -/
theorem real_sign_rightmost (Ru Rt x K X C c ε B Bt T cu cl cv G : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv)
    (hN : Γ ⊢[PRAAx] length Ru ≐ succ K)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt x) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry Ru (rightmost Ru K))))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry Ru (rightmost Ru K))))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry Ru (rightmost Ru K))) G)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt ((ε + B) * cv + cu * Bt) (cl * G * T)) :
    Γ ⊢[PRAAx] φ := by
  have hk : Γ ⊢[PRAAx] lt (rightmost Ru K) (length Ru) :=
    lt_congr (.eqRefl _) hN.eqSymm (Order.lt_succ_of_le (rightmost_bound Ru K))
  have left := all_left_of_rightmost Ru (length Ru) K x
    (le_congr hN.eqSymm (.eqRefl _) (le_refl (succ K)))
    (order_of_difference_sign x _ (sign_of_positive _ hpos))
  exact real_sign_cluster_left Ru Rt x (rightmost Ru K) X C c ε B Bt T cu cl cv G φ hT hcv hk window
    agree regular factor factorUpper factorLower hpos cone close left twisted budget

#print axioms rightmost_point
#print axioms all_left_of_rightmost
#print axioms real_sign_rightmost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterRightmost
