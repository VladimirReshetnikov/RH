import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionReciprocalSupply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFixedNetChoice

/-! Apply the ordinary reciprocal supply to the finite varying-width
selector with the original fixed table net and its failure test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFixedNet

open_ipra
open TwistAuditCertificate (passNet)
open TwistChoiceSelection (parameters candidateBit chosen)
open TwistThetaEulerSchedule (eulerSupply shellCount finalWidth finalCutoff)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaFixedNetChoice (localNets netData netTest choose_fixed_net)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthChoice (tailCost)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionReciprocalSupply (candidateCutoff candidate_mass_exceeds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The head and geometric tail of the excluded reciprocal mass have
this common cap before the fixed test is assembled. -/
def excludedCap (k W : PTm n) := succ (primeCutoff modulus k W)+tailCost modulus k

def eulerCutoff (k W : PTm n) := candidateCutoff (excludedCap k W)

/-- Supply for the exact cap used by the varying-width detector. -/
theorem euler_supply (k W : PTm n) : Γ ⊢[PRAAx] eulerSupply modulus residue k W (eulerCutoff k W) := by
  simpa only [eulerSupply, eulerCutoff, excludedCap] using
    candidate_mass_exceeds (Γ := Γ) (excludedCap k W) (zero : PTm n)

/-- For the original fixed-net detector a local table certificate at
all computed upper widths suffices to select a passing prime. -/
theorem choose_ordinary_fixed_net (k W h J ks points s p z pᵣ : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (localPass : Γ ⊢[PRAAx] localNets modulus residue k W (shellCount (eulerCutoff k W)) h J ks points s p z) :
    let Z := eulerCutoff k W
    let C := marginAtWidth modulus (finalWidth W Z) h
    let D := finalCutoff modulus k W Z
    let X := parameters modulus residue (netData J ks points C)
    let d := chosen netTest D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ passNet modulus d J ks points C := by
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by unfold modulus; ipra_le!
  exact choose_fixed_net modulus residue k W (eulerCutoff k W) h J ks points s p z pᵣ
    hq hW hk localPass (euler_supply k W)

#print axioms euler_supply
#print axioms choose_ordinary_fixed_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFixedNet
