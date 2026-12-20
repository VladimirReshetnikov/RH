import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuerySeed
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection

/-! The anchor at an arbitrary sufficiently late real split stage
has a cap independent of the stage. The same cap works for its real
projection. This assertion alone gives no bound on the imaginary
part of the anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open FarRightConcat (root_sum_congr)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerVerticalProjection (projection_bound)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaRealValues (projection)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open KappaLinkBound (kappaCap kappa_bound)
open KappaLinkCentre (pole_point_chart)
open KappaLinkCollar (marginIndex)
open KappaLinkRootSums (principalCost)
open PrimeRemainderCenterName (source)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open RationalGaussianEmbedding (axis embed_axis)
open ReferenceModelAlgebra (logMean)
open RetainedTaylorEvaluationName (clock)
open RHContourMellinModel (regular normalizer)
open RHContourRealModelReference (anchor)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minimum (q d J : PTm n) :=
  clock (marginIndex q J)+clock (marginIndex (q*d) J)+binaryLength (principalCost q J)+num 3

def value (q d J k : PTm n) :=
  anchor (normalizer q) (chartOrigin J) (regular q J k (unit k)) (twistedRoots q d J k)

ipra_subst value [SegmentPositivityTwisted.subst_twistedRoots]

theorem read (q d J k u : PTm n) (len : Γ ⊢[PRAAx] reportLength u ≐ unit k) :
    let R := regular q J k (reportLength u)
    let S := twistedRoots q d J k
    let z := polePoint J
    Γ ⊢[PRAAx] logMean (normalizer q) (rootSum R (length R) z) (rootSum S (length S) z) ≐
      value q d J k := by
  intro R S z
  have hz := pole_point_chart (Γ := Γ) J
  have eq : Γ ⊢[PRAAx] regular q J k (reportLength u) ≐ regular q J k (unit k) := by ipra_rw [len]
  have hlen : Γ ⊢[PRAAx] length (regular q J k (reportLength u)) ≐ length (regular q J k (unit k)) := congrFst eq
  have hr := root_sum_congr eq hlen hz
  have hs := root_sum_congr (.eqRefl S) (.eqRefl (length S)) hz
  dsimp only [R,S,z,value,anchor] at hr hs ⊢
  ipra_congr (logMean (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,hr,hs]
    using [ReferenceModelAlgebra.subst_logMean]

theorem bound (q d J k : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (late : Γ ⊢[PRAAx] le (minimum q d J) k) :
    Γ ⊢[PRAAx] bounded (value q d J k) (kappaCap q d J) one := by
  let u := monus k (num 3)
  have split : Γ ⊢[PRAAx] k ≐ u+num 3 :=
    (eq_add_of_le (le_trans (le_add_left _ _) late)).eqTrans (add_comm _ _)
  have len : Γ ⊢[PRAAx] reportLength u ≐ unit k := congrAp2 powF split.eqSymm (.eqRefl _)
  have hp : Γ ⊢[PRAAx] le (binaryLength (principalCost q J)) u := by
    ipra_le! with [late,split] using [minimum]
  unfold source at src
  ipra_rcases src as ⟨hq,hd,odd,cop⟩
  exact bound_congr (read q d J k u len) (.eqRefl _) (.eqRefl _)
    (kappa_bound q d J k u hq hd odd cop
      (by ipra_le! with [late] using [minimum]) (by ipra_le! with [late] using [minimum])
      (le_trans (binary_length_correct _).andE₁ (unit_monotone hp)))

theorem real (q d J k : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (late : Γ ⊢[PRAAx] le (minimum q d J) k) :
    let κ := projection (value q d J k)
    Γ ⊢[PRAAx] axis κ ⋏ bounded κ (kappaCap q d J) one :=
  .andI (embed_axis _) (projection_bound _ _ _ (le_refl _) (bound _ _ _ _ src late))

#print axioms read
#print axioms bound
#print axioms real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAnchor
