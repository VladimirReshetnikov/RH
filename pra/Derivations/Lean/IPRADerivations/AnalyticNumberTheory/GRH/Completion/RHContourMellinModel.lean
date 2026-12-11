import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourFixedMellinRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinTablePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalLink

/-! Use the same selected root lists at every right-strip query. The
angle and mesh clocks can advance without changing either split. All
three transfers are made at the error requested by the seed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightPrincipalLink (principal_link)
open FarRightSums (untwistedRoots twistedRoots)
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GeneratedExponentTables (count)
open MellinBridgePower (atomFactor mellinPoint)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalTaylorSplit (roots)
open PrimeWindowTowerPrincipalColumn (principalModel)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RHContourFixedMellinRoots (model_against_window_unit)
open RHContourMellinStageStability (stage)
open RHContourMellinTablePayment (comparisonBits determinant_against_tables)
open StageOneOverlapLogDerivative (progressionPrecision)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)
open WideRightNames (characterNames twistedNames)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def error (q d J ε : PTm n) :=
  one+(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+(ε+splitTransferCost q J)+
    succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8))))

def names (q d a b j s P : PTm n) :=
  let I := atomFactor (mellinPoint a b j (b*one) b) (b*b)
  qmul I (qsub (qadd (characterNames q d s a b j (b*one)) P) (twistedNames q d s a b j (b*one)))

def normalizer (q : PTm n) := StandardGaussianFiniteFolds.naturalPoint (succ (count q))

def regular (q J k L : PTm n) := append (untwistedRoots q J k) (roots q J (reportSplitStage q J L))

theorem model (q d J k L m r a b j s K rb κ P Q ε : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (lo : Γ ⊢[PRAAx] le (two*b) a)
    (hi : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*b))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hm : Γ ⊢[PRAAx] le m (succ k))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (late : Γ ⊢[PRAAx] le m (succ (reportSplitStage q J L)))
    (own : Γ ⊢[PRAAx] le (stage (succ (comparisonBits q m)) q J) (succ k))
    (twist : Γ ⊢[PRAAx] le (stage (succ (comparisonBits q m)) (q*d) J) (succ k))
    (clock : Γ ⊢[PRAAx] le (progressionPrecision (succ (comparisonBits q m)) b) s)
    (hr : Γ ⊢[PRAAx] le (succ m) r)
    (hQ : Γ ⊢[PRAAx] canonical Q)
    (det : Γ ⊢[PRAAx] distanceBounded (qmul (normalizer q) Q) (names q d a b j s P) one (unit r))
    (principal : Γ ⊢[PRAAx] distanceBounded P
      (principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b one a j)) ε (unit m)) :
    let r0 := chartOrigin J
    let z := centeredVertex J b one a j
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ (normalizer q) r0 (regular q J k L) (twistedRoots q d J k) z)
      (windowSide K (chartPole r0 rb) κ (normalizer q) (chartPoint r0 z) Q)
      (error q d J ε) (unit m) := by
  have hH : Γ ⊢[PRAAx] le one (J+num 8) := by ipra_le!
  have vert : Γ ⊢[PRAAx] le j (two*(b*one)) := le_congr (.eqRefl _) (by ipra_ring) hj
  have tables := determinant_against_tables m q d J (succ k) s a b one j P Q hq hd odd cop hb lo hi
    vert hH own twist clock (dyadic_weaken _ _ _ _ _ hr det)
  have split := principal_link q J L b one a j m P ε hq hL hb lo (by ipra_le! with [hi]) vert hH late principal
  exact model_against_window_unit q d J a b j k m K rb κ Q P _ _ hq hd odd cop hb lo hi hj hk hm hQ tables split

#print axioms model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinModel
