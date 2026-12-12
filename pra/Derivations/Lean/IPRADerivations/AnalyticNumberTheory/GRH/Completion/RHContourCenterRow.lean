import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCenterSlack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCloseRoot

/-! Read the arithmetic centre under an arbitrary cutoff binder.
The short source pays only the bit length of its own cutoff, while
the fixed denominator is chosen once for the longest window. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianSignedObservationGrid (rounded)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourAnchorPayment (padding)
open RHContourInitialStages (stage)
open RHContourRealAnchor (value)
open RHContourUpperAnchor (upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst RHContourAnchorPayment.scale
  [RHContourAnchorRetained.collar,RetainedLocalAxisMargin.radiusDenominator,
    RHContourAnchorClearance.subst_denominator,RetainedEulerCenterReadback.lipschitz,
    RetainedTaylorValueLipschitz.cap,RetainedTaylorDegreeBudget.subst_magnitude,
    RetainedTaylorDegreeBudget.subst_outerNumerator,PrimeRemainderPrincipalRealLogDerivative.collarScale,
    PrimeRemainderPrincipalRealLogDerivative.poleDenominator,RightHalfFloorShift.Caps.subst_valueCap]
ipra_subst RHContourAnchorPayment.charge
  [RHContourAnchorSum.error,RHContourAnchorRetained.cost,RHContourAnchorPrincipal.cost,
    RHContourAnchorSecant.error,KappaLinkRootSums.tableCost,KappaLinkRootSums.principalCost,
    PrimeRemainderRetainedRealChart.stepCost,RetainedTaylorDegreeBudget.subst_magnitude,
    RetainedTaylorDegreeBudget.subst_outerNumerator,RHContourAnchorClearance.subst_denominator,
    RetainedTaylorUniformDerivativeBound.subst_derivativeCap,RightHalfFloorShift.Caps.subst_derivativeCap,
    RightHalfFloorShift.Caps.subst_outerNumerator,GeneratedExponentTables.subst_count]
ipra_subst padding
  [RHContourRealAnchor.minimum,RHContourAnchorClearance.subst_marginIndex,
    KappaLinkRootSums.principalCost,RightHalfFloorShift.Caps.subst_derivativeCap,
    RHContourAnchorPrincipal.extra,CutTransferCloseRoot.subst_stageCost,
    GaussianRootSchedule.subst_binaryLength]

private theorem subst_source {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    (source q d).subst σ = source (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [source,Fm.subst_and,Fm.subst_eq,subst_le,AnalyticNumberTheory.Fermat.subst_prime,
    AnalyticNumberTheory.SievePairSum.subst_gcd',par,subst_ap1,one,PTm.subst_succ,PTm.subst_zero]

def ready (q d J t m κ L G : PTm n) :=
  source q d ⋏ le (padding q d J) t ⋏
  (κ ≐ upper (value q d J (stage q d J t m)) m) ⋏ le (unit (L+num 4)) G

ipra_subst ready [subst_source]

def bits (k : PTm n) := binaryLength k+two

ipra_subst bits

theorem at_cutoff (q d J t m κ L G k s F : PTm n)
    (h : Γ ⊢[PRAAx] ready q d J t m κ L G)
    (hk : Γ ⊢[PRAAx] le k (unit L))
    (hs : Γ ⊢[PRAAx] le (centerClock (bits k+two) q J) s)
    (hf : Γ ⊢[PRAAx] le (unit (bits k+two)) F) :
    let x := rounded (center s q d J (table q d)) F
    let w := rounded κ G
    Γ ⊢[PRAAx] le (num 3*k*(F*w.neg+G*x.pos)) (num 3*k*(G*x.neg+F*w.pos)+F*G) := by
  unfold ready at h
  ipra_rcases h as ⟨src,ht,hκ,hg⟩
  have paid : Γ ⊢[PRAAx] le (unit (bits k+two)) G :=
    le_trans (unit_monotone (by ipra_le! with [binary_length_le_of_unit k L hk] using [bits])) hg
  have cut : Γ ⊢[PRAAx] le (num 3*k) (unit (bits k)) := by
    have e : Γ ⊢[PRAAx] unit (bits k) ≐ unit (binaryLength k)*num 4 :=
      (pw_add two (binaryLength k) two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
    have hk' : Γ ⊢[PRAAx] le k (unit (binaryLength k)) := (binary_length_correct k).andE₁
    ipra_rw [e]
    ipra_le! with [hk']
  ipra_rw [hκ]
  exact RHContourCenterSlack.center_slack q d J t m (bits k) s k F G src ht hs hf paid cut

#print axioms at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterRow
