import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterDominance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-!
# The real sign test for clustered roots: the order step on real parts

## The reference argument

`Lib/Analytic/Landau.lean`, lines 194–200 (`exists_Ioi_subset_integrableExpSet`): the residue `c`
of `Ψ` at the real point `a` has `re c ≤ 0` by hypothesis, and `c ≥ 0` because
`(x − a)·Ψ(x) = (x − a)·F(x) ≥ 0` for real `x > a`. The residue is `−r a`, with `r a` proportional
to the total multiplicity `n(a)` of the untwisted zeros at `a` (`IsPolar.landau`, lines 229–248): a
multiple zero only makes the residue larger.

## The finite form

The model at a point `x` is `C − c·(Su − St)`, with `Su`, `St` the root sums of the untwisted and
of the twisted list, `C` the regular part and `c` nonnegative real. `RealSignTest` compares norms:
it needs the term of ONE root to dominate `Su`, hence all other roots far from `x`. Here the
comparison is on real parts, because the terms of a cluster are not real and are not small:

* (a) the window value `X` has `re X ≥ 0`;
* (b) `|X − (C − c·(Su − St))| ≤ ε/T`, `|C| ≤ B/T`, `|St| ≤ Bt/T`, and `c` is nonnegative real
  with `cl/cv ≤ |c| ≤ cu/cv`;
* (c) the dominance `G ≤ re Su + A/D` (`RealClusterDominance.cluster_real_dominant` with
  `A = rightCount·E`);
* (d) the budget `((ε + B)·cv + cu·Bt)·D + cl·A·T < cl·G·T·D`, that is
  `(cl/cv)·(G − A/D) > ε/T + B/T + (cu/cv)·Bt/T`.

Proof: `X + c·Su = (X − model) + C + c·St` has norm at most `β = ε/T + B/T + (cu/cv)·Bt/T`
(`RealSignTest.window_plus_pole` with the pole replaced by the whole sum), so
`re X + re(c·Su) ≤ β`; `re(c·Su) = re c·re Su` because `c` is real; `re X ≥ 0`,
`re c ≥ cl/cv` and `re Su ≥ G − A/D` give `(cl/cv)·(G − A/D) ≤ β`, against the budget. Compared
with `RealSignTest.real_sign_contradiction`, the error of the other roots is multiplied by the
LOWER bound `cl` of the factor, not by the upper bound.

* `axis_real_lower`: a nonnegative real `c` with `|c| ≥ cl/cv` has `re c ≥ cl/cv` (cleared).
* `axis_product_real`: `re (c·S) = re S · re c` for `c` on the real axis.
* `order_step`: the order step on rational codes.
* `real_sign_cluster`: the test for abstract values `Su`, `St`.
* `real_sign_cluster_roots`: the test for the root sums of two lists, with the dominance
  discharged by `cluster_real_dominant`: only the roots to the RIGHT of `x` are separated.
* `real_sign_cluster_left`: the same when every untwisted root is to the left of `x`: no
  separation, budget `(ε + B)·cv + cu·Bt < cl·G·T`.

Hypotheses: those listed, with `1 ≤ T`, `1 ≤ cv` (and `1 ≤ D`, `1 ≤ E`, `k < length Ru`, the three
conditions on `x − Ru_k`, and `rightSeparated` or `allLeft` in the versions for lists). None is
proved here: the sign of the window, the agreement with the model, the bound of the twisted sum,
the choice of `x` and of the root `Ru_k` are inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_congr)
open RationalGaussianEmbedding (axis embed)
open GaussianRationalHorner (qzero qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianPositiveRealArithmetic (sign positive numerator natural_representation)
open RealSignTest (modelAt window_plus_pole)
open RealClusterSign (zle_witness axis_imaginary real_part_ceiling)
open RealClusterCone (realPositive inCone realWithin norm_numerator_value)
open RealClusterDominance (rightCount rightSeparated allLeft cluster_real_dominant
  cluster_real_dominant_left)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- A nonnegative real value with `|c| ≥ cl/cv` has `re c ≥ cl/cv`: `cl·den ≤ cv·num`. -/
theorem axis_real_lower (c cl cv : PTm n) (hcv : Γ ⊢[PRAAx] le one cv)
    (hc : Γ ⊢[PRAAx] positive c) (low : Γ ⊢[PRAAx] lower c cl cv) :
    Γ ⊢[PRAAx] le (cl * denominatorOf (fstT c)) (cv * numerator (fstT c)) := by
  have nv := norm_numerator_value c hc.andE₂
  have z := natEq (axis_imaginary c hc.andE₁)
  have cleared : Γ ⊢[PRAAx] le (cl * cl *
      ((denominatorOf (fstT c) * denominatorOf (sndT c)) *
        (denominatorOf (fstT c) * denominatorOf (sndT c)))) (cv * cv * normNumerator c) :=
    GaussianRationalLowerBounds.lower_to_cleared c (GaussianRationalL1.rawGaussian c)
      (GaussianRationalL1.rawDen c) cl cv (GaussianRationalL1.raw_den_positive c) hcv
      (GaussianRationalL1.raw_represents c) low
  have e : Γ ⊢[PRAAx] cv * cv * normNumerator c ≐
      (cv * (numerator (fstT c) * denominatorOf (sndT c))) *
        (cv * (numerator (fstT c) * denominatorOf (sndT c))) := by
    have z' : 𝔞 (zabs (numeratorOf (sndT c))) = 0 := by
      rw [z]
      simp only [Q.mk_zero, map_zero]
    rw [z'] at nv
    apply deriveNat
    simp only [Q.mk_mul, map_mul]
    linear_combination 𝔞 cv * 𝔞 cv * nv
  have root := Common.le_of_sq_le (le_congr (by ipra_ring) e cleared :
    Γ ⊢[PRAAx] le ((cl * (denominatorOf (fstT c) * denominatorOf (sndT c))) *
        (cl * (denominatorOf (fstT c) * denominatorOf (sndT c))))
      ((cv * (numerator (fstT c) * denominatorOf (sndT c))) *
        (cv * (numerator (fstT c) * denominatorOf (sndT c)))))
  exact Common.mul_cancel_le (RationalArgmin.denominator_positive (sndT c))
    (le_congr (by ipra_ring) (by ipra_ring) root)

/-- `re (c·S) = re S · re c` for `c` on the real axis. -/
theorem axis_product_real (c S : PTm n) (hc : Γ ⊢[PRAAx] axis c) :
    Γ ⊢[PRAAx] fstT (qmul c S) ≐ RationalArithmetic.multiply (fstT S) (fstT c) :=
  (congrFst ((GaussianRationalSyntheticCoefficientValues.qmul_recode_left c S).eqSymm.eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr
        (RationalGaussianEmbedding.axis_roundtrip c hc) (.eqRefl S)).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative (embed (fstT c)) S)))).eqTrans
    (RationalGaussianRealPart.real_product S (fstT c))

/-- The trivial case of the budget: `G·D ≤ A`. -/
theorem budget_small (P G A D T cl : PTm n) (h : Γ ⊢[PRAAx] le (G * D) A) :
    Γ ⊢[PRAAx] le (cl * G * (T * D)) (P * D + cl * A * T) := by
  ipra_le 𝔞 cl * 𝔞 T * sl h + 𝔞 P * 𝔞 D

/-- **The order step on real parts.** For rational codes `x0 ≥ 0`, `c0 ≥ 0`, `s`: if
`x0 + s·c0 ≤ βn/βd`, `G ≤ s + A/D`, `c0 ≥ cl/cv` and `A ≤ G·D`, then
`cl·(G·D − A)·βd ≤ cv·βn·D`. -/
theorem order_step (x0 s c0 G A D βn βd cl cv : PTm n) (hx : Γ ⊢[PRAAx] sign x0)
    (hc : Γ ⊢[PRAAx] sign c0)
    (total : Γ ⊢[PRAAx] upper (RationalArithmetic.add x0 (RationalArithmetic.multiply s c0))
      (fstT (qzero : PTm n)) βn βd)
    (dom : Γ ⊢[PRAAx] upper (natCode G) s A D)
    (low : Γ ⊢[PRAAx] le (cl * denominatorOf c0) (cv * numerator c0))
    (hGA : Γ ⊢[PRAAx] le A (G * D)) :
    Γ ⊢[PRAAx] le (cl * G * D * βd) (cv * βn * D + cl * A * βd) := by
  have repP := RationalRepresentations.represents_multiply (Γ := Γ) s c0 _ _ _ _
    (RationalRepresentations.represents_self s) (natural_representation c0 hc)
  have repS := RationalRepresentations.represents_add (Γ := Γ) x0
    (RationalArithmetic.multiply s c0) _ _ _ _ (natural_representation x0 hx) repP
  obtain ⟨t1, e1⟩ := zle_witness (RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _ repS
    (RationalGaussianRealPart.real_zero_represents one) total)
  obtain ⟨t2, e2⟩ := zle_witness (RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _
    (natCode_represents G) (RationalRepresentations.represents_self s) dom)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul,
    ZT.toZ_ofNat] at e1 e2
  have hpos : Γ ⊢[PRAAx] le one (denominatorOf x0 * (denominatorOf s * denominatorOf c0)) :=
    positive_product _ _ (RationalArgmin.denominator_positive x0)
      (positive_product _ _ (RationalArgmin.denominator_positive s)
        (RationalArgmin.denominator_positive c0))
  apply Common.mul_cancel_le hpos
  ipra_le 𝔞 cv * 𝔞 (numerator x0) * 𝔞 (denominatorOf s) * 𝔞 (denominatorOf c0) * 𝔞 βd * 𝔞 D +
      𝔞 cv * 𝔞 t2 * 𝔞 (numerator c0) * 𝔞 (denominatorOf x0) * 𝔞 βd + 𝔞 cv * 𝔞 t1 * 𝔞 D +
      sl hGA * 𝔞 (denominatorOf s) * 𝔞 (denominatorOf x0) * 𝔞 βd * sl low
    with (𝔞 cv * 𝔞 D) * e1 + (𝔞 cv * 𝔞 (numerator c0) * 𝔞 (denominatorOf x0) * 𝔞 βd) * e2

/-- **The real sign test for clustered roots, abstract sums.** A window value with nonnegative
real part cannot agree with the model `C − c·(Su − St)`, `c > 0` real, when the real part of `Su`
is at least `G − A/D` and the budget holds. -/
theorem real_sign_cluster (Su St X C c ε B Bt T cu cl cv G A D : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (qsub C (qmul c (qsub Su St))) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (twisted : Γ ⊢[PRAAx] bounded St Bt T)
    (dominance : Γ ⊢[PRAAx] upper (natCode G) (fstT Su) A D)
    (budget : Γ ⊢[PRAAx] lt (((ε + B) * cv + cu * Bt) * D + cl * A * T) (cl * G * (T * D))) :
    Γ ⊢[PRAAx] φ := by
  have total := window_plus_pole X C c Su St Su ε B Bt T cu cv zero one hT hcv (le_refl one) agree
    regular factorUpper (GaussianRationalPowerDifference.distance_refl_zero Su one (le_refl one))
    twisted
  have hden : Γ ⊢[PRAAx] le one (T * (cv * one)) :=
    positive_product T (cv * one) hT (positive_product cv one hcv (le_refl one))
  have total' := upper_congr
    ((RationalGaussianRealPart.real_add X (qmul c Su)).eqTrans
      (RationalAlgebra.add_congr (.eqRefl (fstT X)) (axis_product_real c Su factor.andE₁)))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (real_part_ceiling _ _ _ hden total)
  have low := axis_real_lower c cl cv hcv factor factorLower
  refine .orE (le_total (G * D) A) ?_ ?_
  · exact le_lt_absurd φ (budget_small ((ε + B) * cv + cu * Bt) G A D T cl Prf.hyp0) budget.wk
  · have step := order_step (Γ := le A (G * D) :: Γ) (fstT X) (fstT Su) (fstT c) G A D
      ((ε + B) * (cv * one) + cu * zero * T + cu * Bt * one) (T * (cv * one)) cl cv window.wk
      factor.andE₂.wk total'.wk dominance.wk low.wk Prf.hyp0
    have fin : le A (G * D) :: Γ ⊢[PRAAx] le (cv * (cl * G * (T * D)))
        (cv * (((ε + B) * cv + cu * Bt) * D + cl * A * T)) :=
      le_congr (by ipra_ring) (by ipra_ring) step
    exact le_lt_absurd φ (Common.mul_cancel_le hcv.wk fin) budget.wk

/-- **The real sign test for clustered roots.** `x` is a point, `Ru_k` an untwisted root with
`re (x − Ru_k) > 0`, `|im (x − Ru_k)| ≤ re (x − Ru_k)` and `2·G·re (x − Ru_k) ≤ 1`; every other
untwisted root to the RIGHT of `x` is at distance at least `D/E` from `x`; the roots to the left
of `x` are arbitrary (a cluster at `Ru_k` is allowed). Then a window value with nonnegative real
part cannot agree with the model `C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))`. -/
theorem real_sign_cluster_roots (Ru Rt x k X C c ε B Bt T cu cl cv G D E : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt x) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry Ru k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry Ru k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry Ru k)) G)
    (sep : Γ ⊢[PRAAx] rightSeparated Ru (length Ru) x k D E)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      (((ε + B) * cv + cu * Bt) * D + cl * (rightCount Ru (length Ru) x * E) * T)
      (cl * G * (T * D))) :
    Γ ⊢[PRAAx] φ :=
  real_sign_cluster (rootSum Ru (length Ru) x) (rootSum Rt (length Rt) x) X C c ε B Bt T cu cl cv G
    (rightCount Ru (length Ru) x * E) D φ hT hcv window agree regular factor factorUpper
    factorLower twisted
    (cluster_real_dominant Ru (length Ru) x k G D E hD hE hk hpos cone close sep) budget

/-- **The real sign test when every untwisted root is to the left of `x`.** No separation is
needed: the budget is `(ε + B)·cv + cu·Bt < cl·G·T`, that is
`(cl/cv)·G > ε/T + B/T + (cu/cv)·Bt/T`. -/
theorem real_sign_cluster_left (Ru Rt x k X C c ε B Bt T cu cl cv G : PTm n) (φ : Fm PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv)
    (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (modelAt C c Ru Rt x) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry Ru k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry Ru k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry Ru k)) G)
    (left : Γ ⊢[PRAAx] allLeft Ru (length Ru) x)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt ((ε + B) * cv + cu * Bt) (cl * G * T)) :
    Γ ⊢[PRAAx] φ :=
  real_sign_cluster (rootSum Ru (length Ru) x) (rootSum Rt (length Rt) x) X C c ε B Bt T cu cl cv G
    zero one φ hT hcv window agree regular factor factorUpper factorLower twisted
    (cluster_real_dominant_left Ru (length Ru) x k G hk hpos cone close left)
    (lt_congr (by ipra_ring) (by ipra_ring) budget)

#print axioms order_step
#print axioms real_sign_cluster
#print axioms real_sign_cluster_roots
#print axioms real_sign_cluster_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterTest
