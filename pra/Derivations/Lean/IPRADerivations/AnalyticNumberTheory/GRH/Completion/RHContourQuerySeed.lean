import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryReady
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityTwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut

/-! Combine the short-grid determinant, the three explicit integrals
and the fixed Taylor polynomial at the same shifted report vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuerySeed

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open FarRightValue (explicitPart)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourChartPoles (pole)
open RHContourEnvelope (size)
open RHContourMellinDomination (weights)
open RHContourMellinExplicit (explicit)
open RHContourMellinModel (regular normalizer)
open RHContourMellinSample (demand)
open RHContourMellinTablePayment (comparisonBits)
open RHContourMellinTaylor (order)
open RHContourMellinWindow (polynomial)
open RHContourQuery (atPoint base fixed argument lift)
open RHContourQueryModel (cost model_at)
open RHContourQueryStages (guards)
open RHContourRoundedSeed (sample)
open RHContourShortCosts (accuracy weight)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff)
open RHContourShortReady (rowCost)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst regular [LeanProofs.IPRA.Foundations.SequenceComposition.subst_append,
  RealSegmentMargin.subst_untwistedRoots,PrincipalTaylorSplit.subst_roots,
  CutTransferCut.subst_reportSplitStage]
ipra_subst normalizer [NonprincipalExponentCoefficient.subst_naturalPoint]
ipra_subst cost [RHContourMellinModel.error,RHContourPrincipalColumn.cap,
  PrincipalRightUniformSplitTransfer.splitTransferCost,RetainedTaylorSplitQuotientError.comparisonCost,
  PrincipalRightUniformDerivative.derivativeCap,PrincipalRightUniformDerivative.outerNumerator,
  PrincipalRightUniformDerivative.innerNumerator]
ipra_subst comparisonBits

def clocks (q d J H k L b r extra m p T A W N : PTm n) :=
  let f := normalizer q
  let l := bits q b r
  let u := accuracy A (rowCost J H f) l p
  guards q d J k L m ⋏ le (succ m) r ⋏ le (succ (comparisonBits q m)) extra ⋏
    le ((cost q d J+T)*demand J H f p) (unit m) ⋏
    le (RHContourMellinPayment.cost (size J H) l u) extra ⋏
    le (order (size J H) l u) N ⋏ le W (weight A l)

ipra_subst clocks

variable (qF dF bF rF extraF : PTm 1)

def table (x J N t C E K κ : PTm n) :=
  let q := scalarAt qF x
  let g := fixed qF dF bF rF extraF
  let Z := cutoff q (scalarAt bF x) (scalarAt rF x)
  polynomial g N (panels g Z (base x)) (base x) t C E K κ (normalizer q) (chartOrigin J)

def rows (μ : PTm 2) (x t C E K κ W y : PTm n) :=
  let q := scalarAt qF x
  let g := fixed qF dF bF rF extraF
  let Z := cutoff q (scalarAt bF x) (scalarAt rF x)
  weights g μ (panels g Z (base x)) (base x) t C E K κ (normalizer q) W y

def parts (x J t C E K κ m T a j : PTm n) :=
  let q := scalarAt qF x
  let b := scalarAt bF x
  let g := fixed qF dF bF rF extraF
  let Z := cutoff q b (scalarAt rF x)
  let y := atPoint x a j
  let f := normalizer q
  let β := chartPole (chartOrigin J) (pole J C E)
  let s := chartPoint (chartOrigin J) (centeredVertex J b one a j)
  distanceBounded (explicit g g.logClock (argument bF) (lift bF*lift bF)
    (panels g Z y) y t C E K κ f) (explicitPart K β κ f s) T (unit m)

ipra_subst table [panels,subst_scalarAt]
ipra_subst rows [panels,subst_scalarAt]
ipra_subst parts [panels,subst_scalarAt,chartPoint,chartPole,pole,explicitPart,
  ChangedLevelGridMesh.subst_centeredVertex]

theorem at_vertex (μ : PTm 2) (x J H k L N t C E K κ m T p A W y a j : PTm n) :
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let extra := scalarAt extraF x
    let Pw := table qF dF bF rF extraF x J N t C E K κ
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le (two*b) a) →
    (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] clocks q d J H k L b r extra m p T A W N) →
    (Γ ⊢[PRAAx] rows qF dF bF rF extraF μ x t C E K κ W y) →
    (Γ ⊢[PRAAx] parts qF dF bF rF extraF x J t C E K κ m T a j) →
    (Γ ⊢[PRAAx] sample J H Pw K C E κ (normalizer q) (regular q J k L) (twistedRoots q d J k)
      p (centeredVertex J b one a j)) := by
  intro q d b r extra Pw hq hd odd cop hb lo hi hj budget hw ex
  let g := fixed qF dF bF rF extraF
  let z := atPoint x a j
  let Z := cutoff q b r
  let M := panels g Z z
  let l := bits q b r
  let f := normalizer q
  let u := accuracy A (rowCost J H f) l p
  simp only [clocks] at budget
  ipra_rcases budget as ⟨stages,hr,hx,paid,clock,deg,bound⟩
  have model := model_at qF dF bF rF extraF x J k L K (pole J C E) κ m a j
    hq hd odd cop hb lo hi hj stages hr hx
  have h := RHContourQueryReady.at_vertex qF dF bF rF extraF x a j (size J H) N u clock deg
  have hm : Γ ⊢[PRAAx] le M (unit l*nodeDen g z) :=
    le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) h.andE₁.andE₁
  have raw := RHContourQueryPower.report_at qF dF bF rF extraF μ x a j J H Z N l u
    t C E K κ f W y p hb hi hj h.andE₁ h.andE₂ hw
    (RHContourShortReady.rows M _ W A J H f l p hm bound).andE₂
  exact RHContourMellinSample.at_vertex g g.logClock (argument bF) (lift bF*lift bF)
    J H Pw K C E κ f (regular q J k L) (twistedRoots q d J k) p (centeredVertex J b one a j)
    M z t (cost q d J) T m paid model ex raw

#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuerySeed
