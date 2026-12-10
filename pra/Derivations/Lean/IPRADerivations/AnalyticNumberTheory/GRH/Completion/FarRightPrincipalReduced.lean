import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalClosed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalName

/-!
# The far-right identity at a vertex, reduced to inequalities between parameter terms

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 52–58 and 322–351; `Lib/Analytic/Landau.lean`, lines
229–230 (see `FarRightPoint`, module doc).

## What is proved

`far_right_point_reduced`: `FarRightPrincipalClosed.far_right_point_closed` with its hypothesis
`nameTable` (the Dirichlet name of `−L'/L(s, χ₀)` against the Taylor model `1/(s − 1) − G'/G`)
discharged by `FarRightPrincipalName.name_table_strip`, at the name precision
`s₀ = binaryLength b⁴ + m + 1` of the window identity. At `s = a/b + i(j − bH)/b`, `2b ≤ a ≤ 3b`,
`z = centeredVertex J b H a j`, `r0 = chartOrigin J`:

    `|chartModel K' rb κ (count q + 1) r0 (untwistedRoots ++ principalRoots q J u) twistedRoots z
        − windowSide K' (rb − r0) κ (count q + 1) s Q_d|
      ≤ (1 + b⁴·(count q·εu + (εn + splitTransferCost q J) + (count q + 1)·εt))/2^m`.

So every link of the chain of `FarRightPoint` (window ↔ tables, tables ↔ roots, principal name ↔
principal roots, roots ↔ model) and every chart identity is derived at a vertex of the strip.

Not proved here (named hypotheses of `far_right_point_reduced`), all of them conditions on the
point or inequalities between explicit terms, none about a value of a table, a prefix or a name:

* the point, level and twist conditions `hq hd ho hc hb hleft h3 hj hH`, and `hu : m ≤ u`;
* the parameter inequalities of `FarRightPrincipalColumn.principal_column_strip` for the
  parameters `u, steps, Kc, p, R, t, D, B, s, l, r` (`Kc` is the weight clock; the constant `K'`
  of the model is unrelated);
* the name schedule `hrs hXm hlm hKm` and the payment `pay` of
  `FarRightPrincipalName.name_table_strip`.

No choice of the parameters satisfying these inequalities is constructed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalReduced

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open GaussianCoefficientNameBounds (unit)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightVaryingMomentName (momentCutoff momentClock)
open PrincipalRightVaryingMomentProduct (phaseClock)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open DecayGridConcrete (decayPrecision)
open WeightedContourTables (chartPoint chartPole)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open FarRightValue (windowSide)
open FarRightSums (untwistedRoots twistedRoots)
open FarRightLinks (mellinQuadrature tableStage)
open FarRightPrincipalClosed (principalRoots far_right_point_closed)
open FarRightPrincipalColumn (columnError)
open FarRightPrincipalName (name_table_strip)

variable {Γ : List (Fm PTm 1)}

/-- **The far-right identity at a vertex of the strip `2 ≤ Re s ≤ 3`, from inequalities between
parameter terms.** -/
theorem far_right_point_reduced
    (q d J a b H j m u K' rb κ εn steps K p R t D B s l r r₀ : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hu : Γ ⊢[PRAAx] le m u)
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
    (hrs : Γ ⊢[PRAAx] le r₀ (binaryLength (b*b*(b*b))+succ m))
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (cutoff R t))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) p)
    (hKm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) K)
    (pay : Γ ⊢[PRAAx] le ((one*(unit l*unit r)+columnError q J H l r*unit r₀)*unit m)
      (εn*(unit r₀*(unit l*unit r)))) :
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K' rb κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (chartOrigin J)
        (append (untwistedRoots q J (tableStage (decayPrecision q d a b j H m) q d J b))
          (principalRoots q J u))
        (twistedRoots q d J (tableStage (decayPrecision q d a b j H m) q d J b))
        (centeredVertex J b H a j))
      (windowSide K' (chartPole (chartOrigin J) rb) κ
        (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (chartPoint (chartOrigin J) (centeredVertex J b H a j)) (mellinQuadrature q d a b j H m))
      (one*(one+(b*b*(b*b))*(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+
        (εn+splitTransferCost q J)+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))))) (unit m) :=
  far_right_point_closed q d J a b H j m u K' rb κ εn hq hd ho hc hb hleft h3 hj hH hu
    (name_table_strip q J u steps K p b H a j R t D B s l r r₀ (binaryLength (b*b*(b*b))+succ m)
      m εn hq hb hleft h3 hj hH hR hgap hD hP hXB hBD hls hu₀ hu₁ hshell hN₀ hN₁ hp₀ hp₁ hK₀ hK₁
      hKstep payValue payDelta logPay meshPay payFloor hXe hpe hKe hrs hXm hlm hKm pay)

#print axioms far_right_point_reduced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalReduced
