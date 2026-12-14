import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkForms

/-! Read the original network at parameter width I using a computed Fourier frame.

T is the auxiliary packet parameter. Its polynomial, degree and root
are fixed by p, the period H and the number of retained coordinates I.
Only the individual projected inputs need a comparison between the
two presentations. -/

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
open ModularArithmetic (frameInverse subst_frameInverse period_of_square)
open WordField (paddedDegree subst_paddedDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldEquations (f : PTm 2) (a : FamilyNetwork n) (b D I d R S U V T Λ H K c B k x : PTm n) :=
  let F := paddedDegree a.p H I
  let M := fieldForms a.p I T H a.Q b a.m K B k
  parameterPacket (pw a.p (d+d)) a.p D I R S U V ⋏
    distinctResidues H a.Q K ⋏ labelRoutes a.p H a.Q K a.edges a.forward a.r ⋏
    (H*c ≐ B*B) ⋏ neg (dvd a.p B) ⋏ neg (dvd a.p k) ⋏
    shrinkInputs f (pw a.p (d+d)) D a.p I F (polynomial a.p F) T d (volume a.Q b a.m)
      a.edges Λ a.r M ((b*a.m)*H) x

def fieldExponent (f : PTm 2) (a : FamilyNetwork n) (b D d H c k x : PTm n) :=
  sourceExponent f a b D d (fourierWeights H b a.m (c*(k*k))) ((b*a.m)*H) x

theorem projection_of_field (f : PTm 2) (a : FamilyNetwork n)
    (b D I d R S U V T Λ H K c B k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (data : Γ ⊢[PRAAx] fieldEquations f a b D I d R S U V T Λ H K c B k x) :
    Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ (fieldExponent f a b D d H c k x) := by
  unfold fieldEquations at data
  dsimp only at data
  ipra_rcases data as ⟨packet,inj,labels,sq,hB,hk,inputs⟩
  have hi := packet.andE₂.andE₂.andE₂.andE₁
  have resolution := field_routes a.p I T H a.Q b a.m K a.edges a.forward a.inverse a.r c B k
    hp hi inj labels sq hB hk perm
  let F := paddedDegree a.p H I
  let W := fourierWeights H b a.m (c*(k*k))
  let M := fieldForms a.p I T H a.Q b a.m K B k
  have sum := project_shrink_sum f (pw a.p (d+d)) D a.p I R S U V F (polynomial a.p F) T
    d (volume a.Q b a.m) a.edges Λ a.r M W ((b*a.m)*H) x packet resolution.andE₁ inputs
  dsimp only at sum
  ipra_rcases sum as ⟨supp,low,norm,eq⟩
  have main := shrink_resolution a.p F I _ T d a.Q b a.m a.edges a.forward a.inverse Λ a.r M W _
    hp hi resolution.andE₁ (field_fits _ _ hp) perm resolution.andE₂
  exact projection_of_routed_sum a b D I d R S U V Λ _ hp perm packet supp low norm (eq.eqTrans main)

#print axioms projection_of_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
