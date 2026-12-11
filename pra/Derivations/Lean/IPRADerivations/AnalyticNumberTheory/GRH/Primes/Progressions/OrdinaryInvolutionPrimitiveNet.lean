import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLocalPrimitiveReports
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionFixedNet
import IPRADerivations.Core.BinderTactics

/-! Combine ordinary class-prime supply with the primitive local
estimates for the actual modulus-18480 detector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrimitiveNet

open_ipra
open OrdinaryInvolutionFixedNet (eulerCutoff choose_ordinary_fixed_net)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open TwistAuditCertificate (passNet)
open TwistChoiceCount (width)
open TwistChoiceSelection (chosen parameters candidateBit)
open TwistThetaEulerObservation (clock)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaFixedNetChoice (netData netTest)
open TwistThetaLocalPrimitiveReports (shellReports local_nets_from_reports)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- With the primitive estimates for all the original unmarked rows, the
ordinary selector returns an actual prime passing the whole fixed net. -/
theorem choose_ordinary_from_primitive_reports (re im g m : PTm 2)
    (k W h J K S T ks points s p z pᵣ x : PTm n)
    (hW : Γ ⊢[PRAAx] le (width modulus k h) W) (hk : Γ ⊢[PRAAx] le two k)
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le T (J+num 8))
    (hK : Γ ⊢[PRAAx] le T (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock modulus (finalWidth W (eulerCutoff k W)) h))
      (succ ks))
    (reports : Γ ⊢[PRAAx] shellReports re im g m modulus residue k W (shellCount (eulerCutoff k W))
      h J K S T points s p z x) :
    let Z := eulerCutoff k W
    let C := marginAtWidth modulus (finalWidth W Z) h
    let D := finalCutoff modulus k W Z
    let X := parameters modulus residue (netData K ks points C)
    let d := chosen netTest D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ passNet modulus d K ks points C := by
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by unfold modulus; ipra_le!
  have initial : Γ ⊢[PRAAx] le one (width modulus k h) := by ipra_pos using [width]
  have rows := local_nets_from_reports re im g m modulus residue k W (shellCount (eulerCutoff k W))
    h J K S T ks points s p z x hq hW hS hJ hK stage reports
  exact choose_ordinary_fixed_net k W h K ks points s p z pᵣ (le_trans initial hW) hk rows

#print axioms choose_ordinary_from_primitive_reports

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrimitiveNet
