import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialObservation

/-! Evaluate the prime transform on the rounded vertices. This uses
the same panel width and arithmetic cutoff as the real continuation.
Only the auxiliary Euler clock depends on the new denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialModel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open DecayGridCover (cover_of_cutoff)
open DecayGridPoint (radius_positive)
open DecayScheduleHarmonic (gridLevel)
open DecayScheduleSmall (quadratureCost decayPrecisionLevel)
open MellinBridgePower (atomFactor)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourFixedMellinPoint (commonRadius point_ready)
open RHContourInitialObservation (bits timed mesh_read height_read)
open RHContourInitialTransfer (source)
open RHContourShortCompare (spectralPoint)
open RHContourShortGrid (principalClock)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision nameClock)
open StandardGaussianFiniteFolds (naturalPoint)
open TwistScheduleSmall (twistTailLevel)
open WideRightNames (characterNames twistedNames)
open WideRightSchedule (mellin_against_names_wide_on_finer_grid widePrecisionLevel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (k : PTm n) := succ (unit k)

def tails (q b k L m : PTm n) : Fm PTm n :=
  le ((succ (count q)*((two*(L+num 4))*(num 12*(b*b))+one))*unit (succ m+two)) (cutoff k) ⋏
  le (unit (two*twistTailLevel q b (succ m))) (cutoff k)

def minimum (b k L C : PTm n) :=
  gridLevel (cutoff k) C L (quadratureCost (commonRadius b) (b*b) (pw (cutoff k) one))

def precision (q d b k L m v : PTm n) :=
  widePrecisionLevel (num 3) q d b (cutoff k) one (succ m) (principalClock b m) v + bits L m

def clock (q d b k L m v : PTm n) := headPrecision (precision q d b k L m v) b

def names (q d a b j s p : PTm n) :=
  qmul (atomFactor (spectralPoint a b j) (b*b))
    (qsub (qadd (characterNames q d s a b j (b*one)) (principalName q a b j one p))
      (twistedNames q d s a b j (b*one)))

ipra_subst cutoff
ipra_subst tails [twistTailLevel,MellinTwistQuadrature.twistTailError]
ipra_subst minimum [gridLevel,quadratureCost,commonRadius,DecayGridPoint.pointRadius,
  PrimeRemainderMellinActivePrimitive.primitiveCost,PrimeRemainderMellinCutoffKernel.cost,
  PrimeRemainderMellinPowerSum.cost,PrimeRemainderMellinPowerCell.clockCost]
ipra_subst precision [widePrecisionLevel,WideRightCost.twistBridgeCapW,decayPrecisionLevel,
  TwistScheduleSmall.twistPrecisionLevel,twistTailLevel,TwistScheduleErrors.twistBridgeCap,
  TwistScheduleErrors.columnBits,TwistScheduleErrors.signedConst,MellinTwistQuadrature.twistTailError]
ipra_subst clock

theorem clock_paid (q d b k L m v : PTm n) :
    Γ ⊢[PRAAx] le (bits L m) (clock q d b k L m v) :=
  le_trans (le_add_left _ _) (MellinCostSchedule.head_precision_later _ _)

private theorem level (q d b k L m v w : PTm n) (h : Γ ⊢[PRAAx] le w v) :
    Γ ⊢[PRAAx] le (widePrecisionLevel (num 3) q d b (cutoff k) one (succ m) (principalClock b m) w)
      (precision q d b k L m v) ⋏ le (v+v) (precision q d b k L m v) := by
  unfold precision widePrecisionLevel decayPrecisionLevel
  exact .andI (le_trans (add_le_add_right _ (add_le_add_left _ (add_le_add_left _ (add_le_add₂ h h))))
    (le_add_right _ _)) (le_trans (le_add_left _ _) (le_trans (le_add_left _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _))))

variable (g : Grid) (P z B : PTm 1)

theorem at_vertex (q d k x L m a b j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b))
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (h : Γ ⊢[PRAAx] source g k x L m)
    (tail : Γ ⊢[PRAAx] tails q b k L m)
    (grid : Γ ⊢[PRAAx] le (minimum b k L (scalarAt g.source.cutoff x)) (scalarAt g.gridClock x))
    (hz : Γ ⊢[PRAAx] scalarAt z x ≐ spectralPoint a b j) (hB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b)
    (hP : Γ ⊢[PRAAx] scalarAt P x ≐ clock q d b k L m (scalarAt g.gridClock x)) :
    let N := panels g (cutoff k) x
    let s := nameClock (precision q d b k L m (scalarAt g.gridClock x)) b
    Γ ⊢[PRAAx] distanceBounded
      (qmul (naturalPoint (succ (count q))) (sum (nodeBody (timed g P) P z B) N x))
      (names q d a b j s (principalClock b m)) one (unit m) := by
  intro N s
  let v := scalarAt g.gridClock x
  let r := precision q d b k L m v
  let t := timed g P
  let T := cutoff k
  let C := scalarAt g.source.cutoff x
  have hv : Γ ⊢[PRAAx] le (gridLevel T C L (quadratureCost (commonRadius b) (scalarAt B x) (pw T one))) v := by
    ipra_rw [hB] using [gridLevel,quadratureCost,PrimeRemainderMellinActivePrimitive.primitiveCost,
      PrimeRemainderMellinCutoffKernel.cost,PrimeRemainderMellinPowerSum.cost,PrimeRemainderMellinPowerCell.clockCost]
    exact grid
  have ht : Γ ⊢[PRAAx] le (pw T one) C := le_congr (Common.pw_one _).eqSymm (.eqRefl _) h.andE₂.andE₁
  have lo : Γ ⊢[PRAAx] lt b a := by ipra_le! with [hb,left]
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap one a b :=
    .andI (le_of_lt lo) (by ipra_le! with [left])
  have paid := level q d b k L m v _ hv
  have main := mellin_against_names_wide_on_finer_grid t P z B
    (num 3) r (principalClock b m) (principalClock b m) q d a b one j (commonRadius b) T one L x m one
    hq hd odd cop hb lo right tail.andE₁ tail.andE₂
    (le_refl _) hb gap (le_refl _) (le_refl _) (le_refl _) paid.andE₁
    (radius_positive (num 3*b) b (two*b) one hb)
    (by ipra_rw [hz,hB]; exact point_ready a b j hb lo right vert) h.andE₁
    (cover_of_cutoff t _ x h.andE₁ (pw_one_le (Common.one_le_succ _) one) ht) hv paid.andE₂
    hP hz hB twist modulus
    (by change Γ ⊢[PRAAx] scalarAt (RHContourInitialObservation.mesh P) x ≐ _
        rw [mesh_read]; unfold GammaEulerConstantName.mesh
        exact congrMul (.eqRefl _) (congrAp2 powF hP (.eqRefl _)))
    (by change Γ ⊢[PRAAx] le _ (scalarAt (RHContourInitialObservation.height g P) x)
        rw [height_read]
        exact le_congr (congrMul (congrMul (.eqRefl _) (congrAp2 powF hP (.eqRefl _))) (.eqRefl _))
          (.eqRefl _) (le_refl _))
    ht h.andE₂.andE₂.andE₁
  have panels_eq : Γ ⊢[PRAAx] panels t (pw T one) x ≐ N :=
    congrMul (congrPred (Common.pw_one T)) (.eqRefl _)
  exact distance_congr (qmul_congr (.eqRefl _) (sum_index_congr _ panels_eq (.eqRefl _)))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) main

#print axioms clock_paid
#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialModel
