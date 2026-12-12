import IPRADerivations.Analysis.Euler.CompactExhaustion.Tails.GaussianEulerCompactLowerTail
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.Tails.GaussianEulerLowerTailFiniteBudget
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.Tails.GaussianEulerLowerCofinalQuadrature
import IPRADerivations.Analysis.Euler.CompactExhaustion.Cutoffs.GaussianEulerCutoffCauchyComparison

/-!
# The actual lower-cutoff Euler name and its sharp tail bound

The original finite quadrature and the transformed cofinal
observations use the same mesh data. Their finite norm and comparison
errors are removed by an explicit rational gap at the original
requested observation. Coincident cutoffs have a zero-width sample.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerNamedLowerTail

open_ipra
open GaussianGammaIntegralCutoffs (height etaDen top)
open GaussianGammaCompactCutoffGeometry (lowerWidth)
open GaussianGammaCompactCutoffSplit (lowerData)
open GaussianEulerCompactAdditivity (nameF)
open GaussianEulerCompactModulus (lipschitz)
open GaussianEulerIntegrandName (evaluatorF fixedData)
open GaussianEulerLowerCofinalQuadrature (rootMesh transformed)
open GaussianEulerLowerTailRootGrid (timeNumerator timeDenominator)
open GaussianEulerLowerTailPartition (totalWidth)
open GaussianEulerLowerTailRowBound (stepScale)
open GaussianCompactRiemannName (sampled_modulus_congr quadrature quadrature_congr mesh precision)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (qzero positive_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalSlackRemoval (slack slack_removal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (z R B A : PTm n) : Fm PTm n :=
  GaussianGammaEulerCompactQuadrature.source z R B ⋏ GaussianEulerLowerPowerCoefficients.source z R B A
def point (s z R B p q A : PTm n) : PTm n := ap2 nameF s (lowerData z R B p q A)
def result (s z R B p q A : PTm n) : Fm PTm n :=
  bounded (point s z R B p q A) (A*unit s+unit (height p A R)) (unit (height p A R)*unit s)

ipra_subst source
ipra_subst point
ipra_subst result [height, GaussianGammaIntegralCutoffs.tailCoefficient]

theorem split_source (z R B p q A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] GaussianGammaCompactCutoffSplit.source z R B p q A :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ hpq)

theorem finite_source (z R B N p q k : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] source z R B (succ k)) (hpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] GaussianEulerCompactLowerTail.source z R B N p q k
      (lipschitz R (etaDen q (succ k) R) (top q (succ k) R)) :=
  let A := succ k; let E := etaDen q A R; let C := lowerWidth p q A
  let T := top q A R; let L := lipschitz R E T; let K := pw N A
  let hK := GaussianPolynomialPerturbation.power_positive N A hN
  let width := GaussianEulerLowerTailRootGrid.time_width (Γ := Γ) N p q A
  .andI hN (.andI (le_of_lt hpq) (.andI
    (le_congr (.eqRefl _) width.eqSymm
      (positive_product _ _ (GaussianGammaCompactCutoffGeometry.lower_positive p q A h.andE₂.andE₁ hpq) hK))
    (.andI h.andE₂ (sampled_modulus_congr
      ((by ipra_ring : Γ ⊢[PRAAx] K*one ≐ K).eqTrans (GaussianEulerLowerTailRootGrid.time_first N p q A).eqSymm)
      ((mul_comm _ _).eqTrans width.eqSymm)
      ((mul_comm _ _).eqTrans (GaussianEulerLowerTailRootGrid.time_denominator N q A R).eqSymm)
      (.eqRefl _) (.eqRefl _)
      (GaussianCompactIntervalRescaling.rescaled_modulus evaluatorF K one C E L (fixedData z B) hK
        (GaussianEulerCompactAdditivity.compact_input z R B one C E T
          (GaussianGammaCompactCutoffSplit.lower_source z R B p q A (split_source z R B p q A h (le_of_lt hpq)))).andE₂.andE₂.andE₂)))))

theorem cofinal_bound (t z R B p q k : PTm n)
    (h : Γ ⊢[PRAAx] source z R B (succ k)) (hpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] bounded
      (transformed evaluatorF t (succ k) (lowerWidth p q (succ k)) (etaDen q (succ k) R)
        (lipschitz R (etaDen q (succ k) R) (top q (succ k) R)) (top q (succ k) R) (fixedData z B))
      (GaussianEulerLowerTailFiniteBudget.numerator t p q k R (lipschitz R (etaDen q (succ k) R) (top q (succ k) R)))
      (GaussianEulerLowerTailFiniteBudget.denominator t p k R) :=
  let A := succ k; let E := etaDen q A R; let T := top q A R
  let L := lipschitz R E T; let N := rootMesh t L T; let s := precision t T
  let w := GaussianEulerLowerTailRootGrid.time_width (Γ := Γ) N p q A
  bound_congr
    (quadrature_congr evaluatorF (.eqRefl s) w (GaussianEulerLowerTailRootGrid.time_first N p q A) w
      (GaussianEulerLowerTailRootGrid.time_denominator N q A R) (.eqRefl _))
    (.eqRefl _) (.eqRefl _)
    (GaussianEulerLowerTailFiniteBudget.original_radius_conversion _ s t N p q k R L (le_of_lt hpq)
      (le_congr (one_mul _) (mul_comm _ _) (mul_le_mul_right (unit t) (GaussianCompactRiemannName.mesh_positive t L T)))
      (GaussianExponentialReference.unit_monotone (le_trans (le_add_right t T) (le_add_right _ _)))
      (bound_congr (.eqRefl _) (by
        unfold GaussianEulerLowerTailFiniteBudget.oldNumerator GaussianEulerLowerTailFiniteBudget.scale
          GaussianEulerLowerBlockWeight.numerator stepScale
        ipra_ring) (.eqRefl _)
        (GaussianEulerCompactLowerTail.original_finite_lower_tail_bound s z R B N p q k L
          (finite_source z R B N p q k (GaussianEulerLowerCofinalQuadrature.root_mesh_positive t L T) h hpq))))

theorem compared_bound_to_slack (x y A H K s t : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hd : Γ ⊢[PRAAx] distanceBounded x y (two*unit s+unit t) (unit t*unit s))
    (hb : Γ ⊢[PRAAx] bounded y (A*unit t+K*H) (H*unit t)) : Γ ⊢[PRAAx]
    slack x (A*unit s+H) (H*unit s) (K+two) t :=
  let d := positive_product _ _ (unit_positive (Γ := Γ) t) (unit_positive s)
  let b := positive_product _ _ hH (unit_positive t)
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ d b)
    (positive_product _ _ (positive_product _ _ hH (unit_positive s)) (unit_positive t))
    (le_of_eq_add (d := zero) (by unfold unit; ipra_ring))
    (GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ d b hd hb)

theorem original_slack (s t z R B p q k : PTm n)
    (h : Γ ⊢[PRAAx] source z R B (succ k)) (hpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] slack (point s z R B p q (succ k))
      (succ k*unit s+unit (height p (succ k) R)) (unit (height p (succ k) R)*unit s)
      (GaussianEulerLowerTailFiniteBudget.residual (stepScale p q k)
        (lipschitz R (etaDen q (succ k) R) (top q (succ k) R))+two) t :=
  compared_bound_to_slack _ _ _ _ _ s t (unit_positive _)
    (distance_symmetric _ _ _ _ (positive_product _ _ (unit_positive t) (unit_positive s))
      (GaussianEulerLowerCofinalQuadrature.original_lower_observations t s z R B p q (succ k)
        (split_source z R B p q (succ k) h (le_of_lt hpq)) hpq))
    (cofinal_bound t z R B p q k h hpq)

theorem strict_successor_bound (s z R B p q k : PTm n)
    (h : Γ ⊢[PRAAx] source z R B (succ k)) (hpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] result s z R B p q (succ k) :=
  let A := succ k
  slack_removal_at _ _ _ _ (positive_product _ _ (unit_positive _) (unit_positive s))
    (original_slack s (GaussianRationalSlackRemoval.precision (point s z R B p q A)
      (A*unit s+unit (height p A R)) (unit (height p A R)*unit s)
      (GaussianEulerLowerTailFiniteBudget.residual (stepScale p q k) (lipschitz R (etaDen q A R) (top q A R))+two))
      z R B p q k h hpq)

theorem strict_bound (s z R B p q A : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A) (hpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] result s z R B p q A := by
  let φ := source (Syn.shift z) (Syn.shift R) (Syn.shift B) (var 0) ⟶
    result (Syn.shift s) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift p) (Syn.shift q) (var 0)
  have moved := Prf.eqSubst1 φ (GaussianCompactRiemannName.positive_as_successor A h.andE₂.andE₁).eqSymm
    (show Γ ⊢[PRAAx] φ.subst (Syn.inst (succ (monus A one))) by
      simpa [φ] using Prf.impI (strict_successor_bound s z R B p q (monus A one) Prf.hyp0 hpq.wk))
  exact .impE (by simpa [φ] using moved) h

theorem point_zero (s z R B p q A : PTm n) (h : Γ ⊢[PRAAx] lowerWidth p q A ≐ zero) :
    Γ ⊢[PRAAx] point s z R B p q A ≐ qzero :=
  let E := etaDen q A R; let T := top q A R
  (congrAp2 nameF (.eqRefl s)
    (GaussianGammaCompactCutoffSplit.euler_data_congr _ _ _ _ _ _ _ _ _ _ _ (.eqRefl _) h (.eqRefl _) (.eqRefl _))).eqTrans
    (GaussianCompactZeroWidth.observation_zero evaluatorF s one E (lipschitz R E T) T (fixedData z B)
      (GaussianGammaIntegralCutoffs.eta_den_positive q A R))

theorem equal_bound (s z R B p q A : PTm n) (hpq : Γ ⊢[PRAAx] p ≐ q) :
    Γ ⊢[PRAAx] result s z R B p q A := by
  have width : Γ ⊢[PRAAx] lowerWidth p q A ≐ lowerWidth p p A := by
    ipra_congr (lowerWidth (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, hpq.eqSymm, .eqRefl A]
  exact bound_congr (point_zero s z R B p q A (width.eqTrans (GaussianGammaCompactCutoffGeometry.same_lower p A))).eqSymm
    (.eqRefl _) (.eqRefl _) (GaussianEulerNamedUpperTail.zero_bound _ _ (positive_product _ _ (unit_positive _) (unit_positive s)))

theorem lower_observation_bound (s z R B p q A : PTm n)
    (h : Γ ⊢[PRAAx] source z R B A) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] result s z R B p q A :=
  .orE (lt_or_eq_of_le hpq) (strict_bound s z R B p q A h.wk Prf.hyp0)
    (equal_bound s z R B p q A Prf.hyp0)

theorem lower_tail_all (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] GaussianEulerCutoffCauchyComparison.lowerTailBound z R B A := by
  let lift (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  exact .allI (.allI (.allI (.impI (lower_observation_bound (var 2) (lift z) (lift R) (lift B) (var 1) (var 0) (lift A)
    (show _ ⊢[PRAAx] source (lift z) (lift R) (lift B) (lift A) by
      simpa only [lift,Fm.shift,subst_source,Syn.shift] using h.shift.shift.shift).wk Prf.hyp0))))

theorem original_lower_tail_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) (var 2) (var 3) ⟶ GaussianEulerCutoffCauchyComparison.lowerTailBound
      (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (lower_tail_all _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerNamedLowerTail
