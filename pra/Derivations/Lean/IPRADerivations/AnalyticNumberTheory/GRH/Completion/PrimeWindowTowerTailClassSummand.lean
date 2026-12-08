import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTransferSplit

/-!
# A summand of the tail of the scheduled class sum times the kernel of Newman's method

Notation of `PrimeWindowTowerTransferSplit` and `PrimeWindowTowerTailSummand`: the schedule at
`(M, e, J, H, N, g, ρ)` has the mesh `1/b`, `b = 2^β`, and the precision `P`; the tail of the
class sum at a vertex with the real index `a` and the imaginary index `j` has, at the index `i`,
the summand

    entryWeight … t · progressionValue (M^e) t,    t = m + i + 1,

sampled at the root clock `Ks = cutoffClock …` of the schedule at that vertex. The kernel is
`Q = kernelTable p l d (circleCutoff p l d T)`, `R = circleRadius p l d`,
`ρ' = realExponent p l d w`, and `e₀ = tailExponent v t₀ δ b` is the sampled exponent
`-(δ/b)·log t₀` at a cut `t₀`.

* `class_tail_summand_absorbed`: let the real index be `a = a₀ + δ`. For `1 ≤ t₀ ≤ t ≤ 2^B`,
  `w·w̄ = 1`, `1 ≤ d`, the clocks `T ≤ P ≤ v` and `lastIndex R T ≤ tailIndex v t₀ δ b`: if
  `|e₀| ≤ R`, `|e₀ + ē₀| ≤ R`, `|e₀ + ē₀ + ρ'| ≤ R`, `e₀ + ē₀ + ρ'` is a nonpositive real and
  `kernelCap²·(4 + 4·3^R + 1) + (3^R + 1) + 1 ≤ 2^T`, then

      |summand_i · Q(w)| ≤ B·(count(M^e) + 1) · 3·(rootWeight Ks a₀ b t + 1)·(kernelCap + 2·2^Ks) / 8^Ks.

  The bound is `B·(count(M^e) + 1)·3·(2 + kernelCap/2^Ks)` times the real weight
  `(⌊2^Ks·t^(-a₀/b)⌋ + 1)/2^Ks` of the anchor `a₀/b` at the integer `t`. The root clock of the
  schedule is at least `rawClock P b` (`PrimeWindowTowerHeadSchedule.scheduled_root_clock`), so no
  hypothesis on it remains. The logarithmic weight is bounded by `B` and the scaled indicator of
  the class one by `count(M^e) + 1`; neither the vanishing of the weight off the prime powers nor
  the vanishing of the indicator off the class one is used.

The hypotheses on `e₀` are not derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailClassSummand

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalExponentialTail (lastIndex)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalReciprocal (bound_congr bounded_product qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open PrimeRemainderComplexFiniteEuler (weightBody)
open PrimeWindowTowerHeadAgreement (progression_value_bounded)
open PrimeWindowTowerHeadSchedule (scheduled_root_clock)
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius realExponent)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerScheduleClassSum (beta clockFloorK cutoffX precision)
open PrimeWindowTowerTailAbsorption (tailExponent tailIndex)
open PrimeWindowTowerTailSummand (summand_beyond_absorbed)
open PrimeWindowTowerTransferSplit (classData class_tail_summand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A summand of the tail of the scheduled class sum, times the kernel.** The real index of the
vertex is `a₀ + δ`; the integer of the summand is `t = m + i + 1 ≥ t₀`. -/
theorem class_tail_summand_absorbed (M e J H N g ρ a₀ δ j m i t₀ v B p l d T w : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone)
    (ht₀ : Γ ⊢[PRAAx] le one t₀) (hcut : Γ ⊢[PRAAx] le t₀ (succ (m+i)))
    (hB : Γ ⊢[PRAAx] le (succ (m+i)) (GaussianCoefficientNameBounds.unit B))
    (hTP : Γ ⊢[PRAAx] le T (precision M e J H N g ρ))
    (hPv : Γ ⊢[PRAAx] le (precision M e J H N g ρ) v)
    (he : Γ ⊢[PRAAx]
      bounded (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))
        (circleRadius p l d) one)
    (hidx : Γ ⊢[PRAAx]
      le (lastIndex (circleRadius p l d) T)
        (tailIndex v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ))))
    (hx : Γ ⊢[PRAAx]
      bounded
        (qadd (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))
          (point (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))))
        (circleRadius p l d) one)
    (hz : Γ ⊢[PRAAx]
      bounded
        (qadd
          (qadd (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))
            (point
              (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))))
          (realExponent p l d w)) (circleRadius p l d) one)
    (hneg : Γ ⊢[PRAAx]
      positive
        (GaussianRationalMetric.qnegative
          (qadd
            (qadd (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))
              (point
                (tailExponent v t₀ δ (GaussianCoefficientNameBounds.unit (beta M e J N g ρ)))))
            (realExponent p l d w))))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    let b := GaussianCoefficientNameBounds.unit (beta M e J N g ρ)
    let Ks := cutoffClock (cutoffX M e J N g ρ) (clockFloorK M e J H N g ρ)
      (precision M e J H N g ρ) (a₀+δ) b j (b*H) b
    Γ ⊢[PRAAx] bounded
      (qmul
        (inst2 (offB (progressionBody weightBody)) i
          (pairT m (classData M e J H N g ρ (a₀+δ) j)))
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w))
      ((B*succ (count (pw M e)))*
        ((num 3*succ (rootWeight Ks a₀ b (succ (m+i))))*
            (kernelCap p l d*one+two*GaussianCoefficientNameBounds.unit Ks)*
          GaussianCoefficientNameBounds.unit Ks))
      ((one*one)*
        ((GaussianCoefficientNameBounds.unit Ks*GaussianCoefficientNameBounds.unit Ks)*
          GaussianCoefficientNameBounds.unit Ks)) := by
  intro b Ks
  let P := precision M e J H N g ρ
  let t := succ (m+i)
  let Q := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  let LW := logWeight P t
  let WP := weightedPhase Ks P (a₀+δ) b j (b*H) b t
  let PV := progressionValue (pw M e) t
  have hb := unit_positive (Γ := Γ) (beta M e J N g ρ)
  have hD := unit_positive (Γ := Γ) Ks
  have summand : Γ ⊢[PRAAx]
      inst2 (offB (progressionBody weightBody)) i (pairT m (classData M e J H N g ρ (a₀+δ) j)) ≐
        qmul (qmul LW WP) PV :=
    class_tail_summand M e J H N g ρ (a₀+δ) j m i
  have factor := summand_beyond_absorbed p l d T w P v Ks t₀ δ b a₀ P j (b*H) b t hd unit ht₀ hcut
    hb hb hTP hPv (scheduled_root_clock M e J H N g ρ (a₀+δ) j) he hidx hx hz hneg pay
  have coefficient := bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
    (log_weight_bound P t B hB) (progression_value_bounded (pw M e) t)
  have all := bounded_product _ _ _ _ _ _ (positive_product _ _ (le_refl one) (le_refl one))
    (positive_product _ _ (positive_product _ _ hD hD) hD) coefficient factor
  have shuffle : Γ ⊢[PRAAx] qmul (qmul (qmul LW WP) PV) Q ≐ qmul (qmul LW PV) (qmul WP Q) :=
    (qmul_congr (swap_last LW WP PV) (.eqRefl Q)).eqTrans (qmul_associative (qmul LW PV) WP Q)
  exact bound_congr ((qmul_congr summand (.eqRefl Q)).eqTrans shuffle).eqSymm (.eqRefl _)
    (.eqRefl _) all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailClassSummand
