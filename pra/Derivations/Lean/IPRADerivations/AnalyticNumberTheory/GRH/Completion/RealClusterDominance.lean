import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterCone
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterSum
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Core.CongruenceTactic

/-!
# The real part of the root sum near a cluster of roots

`R` is a list of Gaussian rationals, `N` a number of entries, `x` a point,
`rootSum R N x = Σ_{i<N} 1/(x − R_i)`. `RealSignDominance.root_sum_real_dominant` needs every root
other than `R_k` at distance at least `D·η` from `x`; a multiple real zero, returned by an
approximate splitting as a cluster of nearby roots, violates this. Here the separation is asked
only of the roots to the RIGHT of `x`:

* a root with `re (x − R_i) ≥ 0` (to the left of `x`, or at the abscissa of `x`) contributes
  `re (1/(x − R_i)) ≥ 0`, whatever its distance to `x` (`RealClusterSign.real_part_helpful`);
* a root with `re (x − R_i) < 0` and `|x − R_i| ≥ D/E` contributes at least `−E/D`;
* the root `R_k` with `re (x − R_k) > 0`, `|im (x − R_k)| ≤ re (x − R_k)` and
  `2·G·re (x − R_k) ≤ 1` contributes at least `G` (`RealClusterCone.cone_reciprocal_lower`).

Definitions:

* `rightBit q`: the bit of `re q < 0`; `rightCount R N x = Σ_{i<N} rightBit (x − R_i)`, the number
  of roots to the right of `x` (the entry at `k` is counted if it is to the right; under the
  hypotheses of the theorem it is not).
* `rightSeparated R N x k D E`: for `i < N`, `i ≠ k`: `re (x − R_i) < 0` implies
  `|x − R_i| ≥ D/E`.
* `allLeft R N x`: `re (x − R_i) ≥ 0` for every `i < N`.

Results:

* `cluster_real_dominant`: `G ≤ re Σ_{i<N} 1/(x − R_i) + rightCount·E/D`. With `η = 1/(2G)` and
  `E = 2G` this is `re Σ ≥ 1/(2η) − (number of roots right of x)/(D·η)`.
* `right_count_zero`, `separated_of_all_left`, `cluster_real_dominant_left`: if every root is to
  the left of `x`, the count is zero, no separation is needed, and `G ≤ re Σ_{i<N} 1/(x − R_i)`.

Hypotheses: `1 ≤ D`, `1 ≤ E`, `k < N`, the three conditions on `x − R_k`
(`RealClusterCone.realPositive`, `inCone`, `realWithin`), and `rightSeparated` (or `allLeft`).
None of them is proved here. Repeated roots and roots close to `R_k` are allowed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterDominance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalValueBounds (upper upper_congr upper_of_order)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at)
open GaussianRationalSyntheticBounds (natCode)
open GaussianPositiveRealArithmetic (sign subst_sign sign_congr)
open RealClusterSign (real_part_helpful zero_le_of_sign real_part_floor)
open RealClusterCone (realPositive inCone realWithin cone_reciprocal_lower)
open RealClusterSum (realRows sum_real_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bit of `re q < 0`. -/
def rightBit (q : PTm n) : PTm n :=
  monus one (eqb (monus (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos) zero)

ipra_subst rightBit [numeratorOf, ZT.subst]

/-- `re q ≥ 0` gives the bit zero. -/
theorem right_bit_of_sign (q : PTm n) (h : Γ ⊢[PRAAx] sign (fstT q)) :
    Γ ⊢[PRAAx] rightBit q ≐ zero :=
  (congrMonus (.eqRefl one) (eqb_of_eq h)).eqTrans (monus_self one)

/-- `re q < 0` gives the bit one. -/
theorem right_bit_of_neg (q : PTm n) (h : Γ ⊢[PRAAx] neg (sign (fstT q))) :
    Γ ⊢[PRAAx] rightBit q ≐ one :=
  (congrMonus (.eqRefl one) (eqb_of_ne h)).eqTrans (monus_zero one)

/-- The weight of the root with index `var 0` of the list `fstT (var 1)` at the point
`sndT (var 1)`. -/
def rightBody : PTm 2 := rightBit (qsub (sndT (var 1)) (entry (fstT (var 1)) (var 0)))

/-- The number of roots `R_i`, `i < N`, with `re (x − R_i) < 0`. -/
def rightCount (R N x : PTm n) : PTm n := ap2 (LeanProofs.IPRA.sumF rightBody) N (pairT R x)

ipra_subst rightCount

theorem right_at (R x i : PTm n) :
    Γ ⊢[PRAAx] inst2 rightBody i (pairT R x) ≐ rightBit (qsub x (entry R i)) := by
  simp only [rightBody, inst2, subst_rightBit, subst_qsub, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rightBit (qsub (var 0) (entry (var 1) (var 2))) : PTm 3)
    with [snd_pair _ _, fst_pair _ _, .eqRefl i] using [subst_rightBit]

/-- Every root other than `R_k` to the right of `x` is at distance at least `D/E` from `x`. -/
def rightSeparated (R N x k D E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    neg (sign (fstT (qsub (Syn.shift x) (entry (Syn.shift R) (var 0))))) ⟶
    lower (qsub (Syn.shift x) (entry (Syn.shift R) (var 0))) (Syn.shift D) (Syn.shift E))

ipra_subst rightSeparated [Syn.subst_shift, Syn.shift_subst]

/-- Every root is to the left of `x`: `re (x − R_i) ≥ 0` for `i < N`. -/
def allLeft (R N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    sign (fstT (qsub (Syn.shift x) (entry (Syn.shift R) (var 0)))))

ipra_subst allLeft [Syn.subst_shift, Syn.shift_subst]

/-- The row of a root to the left of `x`: `0 ≤ re (1/(x − R_i))`, with any weight. -/
theorem row_left (R x i A D : PTm n) (hs : Γ ⊢[PRAAx] sign (fstT (qsub x (entry R i)))) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (inst2 rootBody i (pairT R x))) A D :=
  upper_of_order _ _ A D (zero_le_of_sign _
    (sign_congr (congrFst (term_at R x i)).eqSymm (real_part_helpful x (entry R i) hs)))

/-- The row of a separated root to the right of `x`: `0 ≤ re (1/(x − R_i)) + E/D`. -/
theorem row_right (R x i D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hn : Γ ⊢[PRAAx] neg (sign (fstT (qsub x (entry R i)))))
    (far : Γ ⊢[PRAAx] lower (qsub x (entry R i)) D E) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (inst2 rootBody i (pairT R x)))
      (inst2 rightBody i (pairT R x) * E) D :=
  upper_congr (.eqRefl _) (congrFst (term_at R x i)).eqSymm
    ((congrMul ((right_at R x i).eqTrans (right_bit_of_neg _ hn)) (.eqRefl E)).eqTrans
      (one_mul E)).eqSymm (.eqRefl D)
    (real_part_floor (reciprocal (qsub x (entry R i))) E D hD
      (GaussianRationalLowerBounds.inverse_bound (qsub x (entry R i)) D E hD hE far))

/-- One row of the cluster: a root other than `R_k` lowers the real part of the root sum by at
most `rightBit·E/D`. -/
theorem cluster_row (R x i D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (sep : Γ ⊢[PRAAx] neg (sign (fstT (qsub x (entry R i)))) ⟶ lower (qsub x (entry R i)) D E) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (inst2 rootBody i (pairT R x)))
      (inst2 rightBody i (pairT R x) * E) D :=
  .orE (eq_or_ne (monus (numeratorOf (fstT (qsub x (entry R i)))).neg
      (numeratorOf (fstT (qsub x (entry R i)))).pos) zero)
    (row_left R x i _ D Prf.hyp0)
    (row_right R x i D E hD.wk hE.wk Prf.hyp0 (sep.wk.impE Prf.hyp0))

/-- The rows of the cluster. -/
theorem cluster_rows (R N x k D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (sep : Γ ⊢[PRAAx] rightSeparated R N x k D E) :
    Γ ⊢[PRAAx] realRows rootBody rightBody N (pairT R x) (pairT R x) k E D := by
  refine .allI (.impI (.impI ?_))
  have h := cluster_row (Γ := neg (var 0 ≐ Syn.shift k) :: lt (var 0) (Syn.shift N) ::
      Γ.map Fm.shift) (Syn.shift R) (Syn.shift x) (var 0) (Syn.shift D) (Syn.shift E)
    (Order.shift_one_le hD).wk.wk (Order.shift_one_le hE).wk.wk
    ((sep.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)
  simpa only [Syn.shift, subst_pairT] using h

/-- **The real part of the root sum near a cluster.** If `re (x − R_k) > 0`,
`|im (x − R_k)| ≤ re (x − R_k)`, `2·G·re (x − R_k) ≤ 1`, and every other root to the right of `x`
is at distance at least `D/E` from `x`, then
`G ≤ re Σ_{i<N} 1/(x − R_i) + (number of roots right of x)·E/D`. -/
theorem cluster_real_dominant (R N x k G D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k N)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry R k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry R k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry R k)) G)
    (sep : Γ ⊢[PRAAx] rightSeparated R N x k D E) :
    Γ ⊢[PRAAx] upper (natCode G) (fstT (rootSum R N x)) (rightCount R N x * E) D :=
  sum_real_lower rootBody rightBody N (pairT R x) (pairT R x) k (natCode G) E D hD hk
    (cluster_rows R N x k D E hD hE sep)
    (rationalLE_congr (.eqRefl _) (congrFst (term_at R x k)).eqSymm
      (cone_reciprocal_lower (qsub x (entry R k)) G hpos cone close))

/-! ## Every root to the left of the point -/

/-- If every root is to the left of `x`, no root is counted. -/
theorem right_count_zero (R N x : PTm n) (h : Γ ⊢[PRAAx] allLeft R N x) :
    Γ ⊢[PRAAx] rightCount R N x ≐ zero := by
  refine LeanProofs.IPRA.sum_zero_of_bounded rightBody (pairT R x) N (.allI (.impI ?_))
  have e := (right_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (Syn.shift R)
    (Syn.shift x) (var 0)).eqTrans (right_bit_of_sign _ (h.allOpen.wk.impE Prf.hyp0))
  simpa only [Syn.shift, subst_pairT] using e

/-- If every root is to the left of `x`, the separation of the roots to the right holds. -/
theorem separated_of_all_left (R N x k D E : PTm n) (h : Γ ⊢[PRAAx] allLeft R N x) :
    Γ ⊢[PRAAx] rightSeparated R N x k D E :=
  .allI (.impI (.impI (.impI (.botE _ (.impE Prf.hyp0 (h.allOpen.wk.wk.wk.impE Prf.hyp2))))))

/-- **The real part of the root sum when every root is to the left of `x`**:
`G ≤ re Σ_{i<N} 1/(x − R_i)`, with no separation. -/
theorem cluster_real_dominant_left (R N x k G : PTm n) (hk : Γ ⊢[PRAAx] lt k N)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry R k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry R k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry R k)) G)
    (left : Γ ⊢[PRAAx] allLeft R N x) :
    Γ ⊢[PRAAx] upper (natCode G) (fstT (rootSum R N x)) zero one :=
  upper_congr (.eqRefl _) (.eqRefl _)
    ((congrMul (right_count_zero R N x left) (.eqRefl one)).eqTrans (zero_mul one)) (.eqRefl one)
    (cluster_real_dominant R N x k G one one (le_refl one) (le_refl one) hk hpos cone close
      (separated_of_all_left R N x k one one left))

#print axioms cluster_real_dominant
#print axioms cluster_real_dominant_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterDominance
