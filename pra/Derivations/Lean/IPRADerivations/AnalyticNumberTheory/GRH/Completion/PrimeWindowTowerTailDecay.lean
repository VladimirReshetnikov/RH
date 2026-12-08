import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircle

/-!
# The kernel of Newman's method against a decaying exponential

Notation of `PrimeWindowTowerKernelCircle`: `S_K(x) = scalarSum x K`, the kernel is
`Q = kernelTable p l d K` at the cutoff `K = circleCutoff p l d T`, `|Q(w)|² = kernelNorm p l d T w`,
and `ρ = realExponent p l d w = (κ·s + (2·κ + λ))·s - 4` is twice the real part of the exponent of
the kernel at a point `w` of the unit circle, `s = w + w̄`.

* `sign_of_order`: a rational above a nonnegative rational is nonnegative.
* `scalar_sum_negative`: for a real `z ≤ 0` with `|z| ≤ R` and `K = rectangleCutoff R T`,

      S_K(z) ≤ 1 + 1/2^T.

  The finite exponential sum at a nonpositive real argument is at most one, up to the error of the
  product formula `S_K(z)·S_K(-z) ≈ S_K(0)`.
* `kernel_against_decay`: for `w·w̄ = 1` and every `x` with `|x| ≤ circleRadius`,
  `|x + ρ| ≤ circleRadius` and `x + ρ` a nonpositive real,

      |Q(w)|²·S_K(x) ≤ 1 + (3^R + 2)/2^T.

  No hypothesis on the sign of `Re w` is used. In the variable `z = c + w/X` of Newman's method
  (`κ = X/4`, `λ = U/X`) a factor `t^(-(z - z₀))` with a real anchor `z₀` has squared absolute
  value `exp(x)` with `x = -2·Re(z - z₀)·log t`, so the hypothesis `x + ρ ≤ 0` reads

      2·Re(z - z₀)·log t ≥ (κ·s + (2·κ + λ))·s - 4.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianPositiveExponentialProduct (positive_scalar_sum real_product)
open GaussianPositiveExponentialTermBound (original_term_le)
open GaussianPositiveRealArithmetic (positive positive_one sign)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_canonical sum_index_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bounded_negative qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarExponentialProductTail (actual_scalar_product_dyadic rectangleCutoff)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_of_order upper_of_radius upper_order_left
  upper_triangle_same)
open PrimeWindowTowerKernelCircle
open PrimeWindowTowerKernelCircleAlgebra (add_negative_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A rational above a nonnegative rational is nonnegative. -/
theorem sign_of_order (a b : PTm n) (ha : Γ ⊢[PRAAx] sign a) (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] sign b := by
  have hD := Common.pos_of_one_le (RationalArgmin.denominator_positive (Γ := Γ) a)
  unfold sign at ha ⊢
  unfold rationalLE RationalArgmin.left at h
  apply mul_le_cancel_at hD
  ipra_le sl h+𝔞 (denominatorOf b)*sl ha

/-- **The finite exponential sum at a nonpositive real.** For `|z| ≤ R`, `-z` a nonnegative real
and `K = rectangleCutoff R T`: `S_K(z) ≤ 1 + 1/2^T`. -/
theorem scalar_sum_negative (z R T : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (hneg : Γ ⊢[PRAAx] positive (qnegative z)) :
    Γ ⊢[PRAAx] upper (fstT (scalarSum z (rectangleCutoff R T))) (fstT (qone : PTm n)) one
      (pw two T) := by
  let K := rectangleCutoff R T
  let a := scalarSum z K
  let b := scalarSum (qnegative z) K
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have hb : Γ ⊢[PRAAx] positive b := positive_scalar_sum _ K hneg
  have prod := actual_scalar_product_dyadic z (qnegative z) R T hR hz
    (bounded_negative _ _ one (le_refl one) hz)
  have reading : Γ ⊢[PRAAx] distanceBounded (qmul a b) qone one (pw two T) :=
    distance_congr (.eqRefl _)
      ((sum_index_congr scalarBody (.eqRefl _) (add_negative_cancel z)).eqTrans
        (scalar_zero_point K)) (.eqRefl _) (.eqRefl _) prod
  have top : Γ ⊢[PRAAx] upper (fstT (qmul a b)) (fstT (qone : PTm n)) one (pw two T) :=
    upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hT reading)
  have lower : Γ ⊢[PRAAx] rationalLE (fstT (qone : PTm n)) (fstT b) :=
    rationalLE_congr (congrFst (GaussianScalarExponentialDiagonal.coefficient_zero _)) (.eqRefl _)
      (original_term_le (qnegative z) zero K hneg (zero_le _))
  refine .orE (RationalArgmin.total (fstT a) (fstT (qone : PTm n)))
    (upper_of_order _ _ _ _ Prf.hyp0) ?_
  have ha : (rationalLE (fstT (qone : PTm n)) (fstT a)::Γ) ⊢[PRAAx] sign (fstT a) :=
    sign_of_order _ _ positive_one.andE₂ Prf.hyp0
  have mono := RationalArithmetic.multiply_monotone (fstT a) (fstT (qone : PTm n)) (fstT b) ha
    lower.wk
  have unitRight : (rationalLE (fstT (qone : PTm n)) (fstT a)::Γ) ⊢[PRAAx]
      RationalArithmetic.multiply (fstT a) (fstT (qone : PTm n)) ≐ fstT a :=
    (real_product a qone RationalGaussianEmbedding.axis_one).eqSymm.eqTrans
      (congrFst (qmul_one_right a (sum_canonical _ _ _)))
  have order := rationalLE_congr unitRight (real_product a b hb.andE₁.wk).eqSymm mono
  exact upper_order_left (fstT a) (fstT (qmul a b)) (fstT (qone : PTm n)) one (pw two T) order
    top.wk

section Circle

variable (p l d T w : PTm n)

/-- **The kernel against a decaying exponential.** For `w·w̄ = 1`, `|x| ≤ circleRadius`,
`|x + ρ| ≤ circleRadius` and `x + ρ` a nonpositive real:
`|Q(w)|²·S_K(x) ≤ 1 + (3^R + 2)/2^T`. -/
theorem kernel_against_decay (x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (hx : Γ ⊢[PRAAx] bounded x (circleRadius p l d) one)
    (hz : Γ ⊢[PRAAx] bounded (qadd x (realExponent p l d w)) (circleRadius p l d) one)
    (hneg : Γ ⊢[PRAAx] positive (qnegative (qadd x (realExponent p l d w)))) :
    Γ ⊢[PRAAx] upper
      (fstT (qmul (kernelNorm p l d T w) (scalarSum x (circleCutoff p l d T))))
      (fstT (qone : PTm n)) (circleCap p l d+one) (pw two T) := by
  have hT : Γ ⊢[PRAAx] le one (pw two T) := pw_one_le Common.one_le_two T
  have reading := kernel_times_exponential p l d T w x hd unit hx
  have first := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hT reading)
  have second := scalar_sum_negative (qadd x (realExponent p l d w)) (circleRadius p l d) T
    (circle_radius_positive p l d hd) hz hneg
  exact upper_triangle_same hT first second

end Circle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailDecay
