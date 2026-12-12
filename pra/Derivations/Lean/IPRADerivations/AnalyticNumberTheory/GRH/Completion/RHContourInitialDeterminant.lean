import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialVertex

/-! Compare the rounded prime quadrature to the split root lists.
The principal column uses the prescribed split length. A single
auxiliary observation at the rounded denominator is sufficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourInitialModel (at_vertex tails minimum clock precision clock_paid cutoff)
open RHContourInitialObservation (timed bits compare)
open RHContourInitialTransfer (source)
open RHContourInitialVertex (prime)
open RHContourMellinModel (model regular normalizer)
open RHContourMellinTablePayment (comparisonBits)
open RHContourPrincipalColumn (cap)
open RHContourPrincipalPayment (principal)
open RHContourQueryModel (cost)
open RHContourQueryStages (guards)
open RHContourShortCompare (spectralPoint)
open RHContourShortGrid (principalClock)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open StageOneOverlapClassSum (nameClock)
open StageOneOverlapLogDerivative (progressionPrecision)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)} (h : Grid) (P z B : PTm 1)

def clocks (q d k x L m b : PTm n) : Fm PTm n :=
  let v := scalarAt h.gridClock x
  let s := nameClock (precision q d b k L (succ m) v) b
  tails q b k L (succ m) ⋏
    le (minimum b k L (scalarAt h.source.cutoff x)) v ⋏
    scalarAt P x ≐ clock q d b k L (succ m) v ⋏
    le (bits L (succ m)) (scalarAt h.logClock x) ⋏
    le (progressionPrecision (succ (comparisonBits q m)) b) s

ipra_subst clocks [subst_scalarAt]

private theorem difference (a b c m : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded b c one (unit (succ m))) :
    Γ ⊢[PRAAx] distanceBounded (qsub a c) (qsub a b) one (unit m) := by
  have near := GaussianExponentialReference.dyadic_weaken b c one m _ (le_succ_self m) h
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) near

theorem at_vertex_model (q d J k x L m a b j t l K rb κ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (left : Γ ⊢[PRAAx] le (two*b) a)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b))
    (twist : Γ ⊢[PRAAx] scalarAt h.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt h.source.modulus x ≐ q)
    (src : Γ ⊢[PRAAx] source h k x L (succ m))
    (pay : Γ ⊢[PRAAx] clocks h P q d k x L m b)
    (stages : Γ ⊢[PRAAx] guards q d J t l m)
    (hz : Γ ⊢[PRAAx] scalarAt z x ≐ spectralPoint a b j)
    (hB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b) :
    let w := centeredVertex J b one a j
    let r := chartOrigin J
    let f := normalizer q
    let Q := prime h z B (panels h (cutoff k) x) x
    Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r (regular q J t l) (twistedRoots q d J t) w)
      (windowSide K (chartPole r rb) κ f (chartPoint r w) Q) (cost q d J+one) (unit m) := by
  intro w r f Q
  let v := scalarAt h.gridClock x
  let s := nameClock (precision q d b k L (succ m) v) b
  let p := principalClock b (succ m)
  let Q' := prime (timed h P) z B (panels h (cutoff k) x) x
  simp only [clocks] at pay
  ipra_rcases pay as ⟨tail,mesh,hP,late,later⟩
  have names := at_vertex h P z B q d k x L (succ m) a b j hq hd odd cop hb left right vert
    twist modulus src tail mesh hz hB hP
  have aligned := compare h P z B k x L (succ m) (succ m) a b j src late
    (le_congr (.eqRefl _) hP.eqSymm (clock_paid q d b k L (succ m) v)) hb hz hB
  simp only [guards] at stages
  ipra_rcases stages as ⟨ht,hl,hm,ht',stage,own,other,hp⟩
  have raw := principal q J l m p b a j hq hb left right vert hl hm
    (by ipra_le! using [p,principalClock]) hp
  have modeled := model q d J t l m (succ m) a b j s K rb κ
    (principalName q a b j one p) Q' (cap q J) hq hd odd cop hb left right vert
    ht ht' hl stage own other later (le_refl _) (sum_canonical _ _ _) names raw
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive _) modeled
    (difference _ _ _ m aligned)

#print axioms at_vertex_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDeterminant
