import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistPrincipal

/-!
# The Dirichlet name of `−L'/L(s, χ₀)` against the Taylor model on the strip `2 ≤ Re s ≤ 3`

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 52–58 and 338–348:
`−L'/L(s, χ₀) = 1/(s − 1) − E'/E(s)` for `E = (s − 1)·L(s, χ₀)`, `Re s > 1`.

## What is proved

`name_table_strip`: at a vertex `z = centeredVertex J b H a j` with `2b ≤ a ≤ 3b`, `j ≤ 2bH`,
`H ≤ J + 8`,

    `|principalName q a b j H s₀ − principalModel q J (reportStage q J u) z| ≤ εn/2^m`,

the hypothesis `nameTable` of `FarRightPrincipalClosed.far_right_point_closed`. It is the triangle
of

* `PrincipalRightVaryingMomentName.prefix_against_name`: the Euler prefix
  `Σ_{t ≤ X, gcd(t,q)=1} Λ(t)·t^{-s}` at the cutoff `X = cutoff R t` and the clocks `p`, `K` is
  within `1/2^r₀` of the name at every precision `s₀ ≥ r₀`;
* `FarRightPrincipalColumn.principal_column_strip`: the Euler prefix is within
  `columnError q J H l r/(2^l·2^r)` of the Taylor model.

Not proved here: the hypotheses are the position of the vertex and inequalities between explicit
terms: those of `principal_column_strip` (see its module doc), the name schedule
`hrs : r₀ ≤ s₀`, `hXm : momentCutoff r₀ b 0 ≤ cutoff R t`, `hlm, hKm : momentClock r₀ b 0 ≤ p, K`,
and the payment `pay : (2^l·2^r + columnError·2^r₀)·2^m ≤ εn·2^r₀·2^l·2^r`. No hypothesis concerns a
value of the table, of a prefix or of the name. A choice of the parameters
`u, steps, K, p, R, t, D, B, s, l, r, r₀` satisfying all of them (a schedule in the sense of
`PrimeWindowTowerScheduleClassSum`, which does this near `1`) is not constructed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open MellinTwistPrincipal (principalName)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightVaryingMomentName (momentCutoff momentClock prefix_against_name)
open PrincipalRightVaryingMomentProduct (phaseClock)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open PrimeWindowTowerPrincipalColumn (principalModel)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open FarRightPrincipalColumn (columnError principal_column_strip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The principal name against the Taylor model at a vertex of the strip `2 ≤ Re s ≤ 3`.** -/
theorem name_table_strip (q J u steps K p b H a j R t D B s l r r₀ s₀ m εn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hleft : Γ ⊢[PRAAx] le (two*b) a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hgap : Γ ⊢[PRAAx] gap R a b)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hXB : Γ ⊢[PRAAx] le (cutoff R t) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hls : Γ ⊢[PRAAx] le l s)
    (hu₀ : Γ ⊢[PRAAx] le (queryStage q J s a j (b*H)) u)
    (hu₁ : Γ ⊢[PRAAx] le (queryStage q J s (a*D+b) (j*D) ((b*D)*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost (num 3+H+one+one) R*unit s) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff R t) (length q J (witnessLength s q J a j (b*H)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff R t)
      (length q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J a j (b*H)) steps a b j (b*H) b) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
        ((b*D)*H) (b*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength s q J a j (b*H)) p b) K)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) p (b*D)) K)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D) K)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit l) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff R t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit l)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit l) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit l) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*num 8)) (unit l))
    (hXe : Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r))
      (cutoff R t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock r (cutoff R t)) p)
    (hKe : Γ ⊢[PRAAx] cutoffClocks (cutoff R t) K p a b j (b*H) b)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (cutoff R t))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) p)
    (hKm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) K)
    (pay : Γ ⊢[PRAAx] le ((one*(unit l*unit r)+columnError q J H l r*unit r₀)*unit m)
      (εn*(unit r₀*(unit l*unit r)))) :
    Γ ⊢[PRAAx] distanceBounded (principalName q a b j H s₀)
      (principalModel q J (reportStage q J u) (centeredVertex J b H a j)) εn (unit m) := by
  have ha : Γ ⊢[PRAAx] lt b a :=
    le_trans (show Γ ⊢[PRAAx] le (succ b) (two*b) by ipra_le! with [hb]) hleft
  have hr₀ : Γ ⊢[PRAAx] le one (unit r₀) := unit_positive r₀
  have hlr : Γ ⊢[PRAAx] le one (unit l*unit r) :=
    positive_product _ _ (unit_positive l) (unit_positive r)
  have name : Γ ⊢[PRAAx] distanceBounded (eulerPrefix q p K p a b j (b*H) b (cutoff R t) zero)
      (principalName q a b j H s₀) one (unit r₀) :=
    prefix_against_name r₀ s₀ q p K p a b j (b*H) b (cutoff R t) zero hb ha hb hrs hXm hlm hKm hlm
  have column := principal_column_strip q J u steps K p b H a j R t D B s l r hq hb hleft h3 hj hH
    hR hgap hD hP hXB hBD hls hu₀ hu₁ hshell hN₀ hN₁ hp₀ hp₁ hK₀ hK₁ hKstep payValue payDelta
    logPay meshPay payFloor hXe hpe hKe
  exact distance_radius_mono _ _ _ _ εn (unit m) (positive_product _ _ hr₀ hlr) (unit_positive m)
    pay (distance_triangle _ _ _ _ _ _ _ hr₀ hlr (distance_symmetric _ _ _ _ hr₀ name) column)

#print axioms name_table_strip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalName
