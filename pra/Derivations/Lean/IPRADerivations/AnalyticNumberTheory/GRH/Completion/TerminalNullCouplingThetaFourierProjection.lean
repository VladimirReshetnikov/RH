import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierRoutes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FrameNormalization

/-! A sufficient condition on the projected input of each Fourier form.

H characters, each repeated c times, give frame bound B² = H*c.
The scale reduces 1/(B*k) modulo p. Combining the repetitions gives
the weight c*k² for each form in every local coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ModularArithmetic (frameInverse frame_normalization)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourierData (p I P T Z H Q K E A r c B k : PTm n) :=
  le one H ⋏ separatedPowers p I P T Z H ⋏ distinctResidues H Q K ⋏ labelRoutes p H Q K E A r ⋏
  (H*c ≐ B*B) ⋏ neg (dvd p B) ⋏ neg (dvd p k)

theorem fourier_resolution (p I P T Z H Q b m K E A J r c B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hP : Γ ⊢[PRAAx] lt P (pw p I))
    (perm : Γ ⊢[PRAAx] routes A J Q r) (data : Γ ⊢[PRAAx] fourierData p I P T Z H Q K E A r c B k) :
    Γ ⊢[PRAAx] gramRoutes p I P T Q b m E A r
      (fourierForms p I P T Z H Q b m K (frameInverse p B k)) (fourierWeights H b m (c*(k*k))) ((b*m)*H) := by
  unfold fourierData at data
  ipra_rcases data as ⟨hH,root,inj,labels,sq,hB,hk⟩
  exact gram_routes_of_fourier p I P T Z H Q b m K E A J r _ _ hp hI hP hH root perm labels inj
    (frame_normalization _ _ _ _ _ hp sq hB hk)

/-- Construct the weighted projected source from the individual curve
inputs. The hypotheses contain no pairing or matrix sum. -/
theorem projection_of_fourier (f : PTm 2) (a : FamilyNetwork n)
    (b D I d R S U V P T Λ Z H K c B k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V)
    (hP : Γ ⊢[PRAAx] lt P (pw a.p I))
    (data : Γ ⊢[PRAAx] fourierData a.p I P T Z H a.Q K a.edges a.forward a.r c B k)
    (inputs : Γ ⊢[PRAAx] formInputs f (pw a.p (d+d)) D a.p I P T d (volume a.Q b a.m) a.edges Λ a.r
      (fourierForms a.p I P T Z H a.Q b a.m K (frameInverse a.p B k)) ((b*a.m)*H) x) :
    Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ
      (sourceExponent f a b D d (fourierWeights H b a.m (c*(k*k))) ((b*a.m)*H) x) := by
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have res := fourier_resolution a.p I P T Z H a.Q b a.m K a.edges a.forward a.inverse a.r c B k
    hp hI hP perm data
  exact projection_of_forms f a b D I d R S U V P T Λ _ _ _ x hp perm
    (.andI packet (.andI hP (.andI res inputs)))

#print axioms fourier_resolution
#print axioms projection_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
