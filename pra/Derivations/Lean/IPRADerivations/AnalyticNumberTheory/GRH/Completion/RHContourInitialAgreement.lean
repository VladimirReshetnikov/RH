import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealInitialClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealLength

/-! At the actual initial demand, restrict the high-degree signed
polynomial to the continuation degree and add the finite correction.
The result compares the actual first window with the corrected germ. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (window_at)
open BlockCoverFloor (window_stage)
open ChartRecentringGuard (constantCap)
open FinitePolePilotDisk (innerAgreement)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart polarCap)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialDiskFit (approximation chart of_approximation)
open RHContourInitialFit (corrected_germ)
open RHContourInitialPrime (count)
open RHContourInitialSplit (table agree corrected)
open RHContourRealBound (windows)
open RHContourRealClocks (extra)
open RHContourRealInitialClock (floor paid)
open RHContourRealLength (level)
open RHContourRealModelReference (anchor)
open ZeroFreeModelChart (zeroFreeBounds)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

theorem window (b : PTm 1) (T P x : PTm n) :
    let p := initialDemand (constantCap b) (extra g b) T P x
    Γ ⊢[PRAAx] inst3 (windows g b) zero p x ≐ count g (level g b T P x) x := by
  intro p
  unfold windows
  rw [window_at]
  exact window_stage g _ x

theorem agreement (α τ : PTm 2)
    (K rb f r0 R S c μ F M V A0 AR A p N I x D Q : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 R S c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r0 R S) R
      (reducedList (qnegative (reciprocal f)) r0 R) S (reducedList (reciprocal f) r0 S) M)
    (hμ : Γ ⊢[PRAAx] bounded μ one V)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap R S F M) AR)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) A)
    (hp : Γ ⊢[PRAAx] le (floor R S F M A0 AR A) p)
    (hI : Γ ⊢[PRAAx] le I N)
    (tail : Γ ⊢[PRAAx] agree α τ I N x)
    (near : Γ ⊢[PRAAx] approximation (table g τ D N x) K rb f r0 R S c μ (p+two)) :
    let d := inst3 degreeProgram zero p x
    (Γ ⊢[PRAAx] le d D) →
    (Γ ⊢[PRAAx] corrected g α τ I d x Q (chart K rb f r0 R S c μ d)) →
    (Γ ⊢[PRAAx] innerAgreement (table g α d N x) Q p) := by
  intro d hd addition
  have clocks := paid R S F M A0 AR A zero p x hp
  have fit := of_approximation _ _ _ _ _ _ _ _ _ d F M one V A0 AR A (p+two)
    hF hV far bounds hμ wide hA0 hAR hA clocks.andE₁ near
  have eq : Γ ⊢[PRAAx] p+two ≐ succ (succ p) := by ipra_ring
  ipra_rw [eq] at fit
  exact corrected_germ g α τ I D d N x Q _ _ _ _ _ _ _ _ _ _ p
    hI tail addition hd clocks.andE₂ fit

#print axioms window
#print axioms agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialAgreement
