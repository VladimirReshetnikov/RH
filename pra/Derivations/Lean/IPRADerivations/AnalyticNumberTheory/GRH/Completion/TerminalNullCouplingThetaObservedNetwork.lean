import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReturnProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReturnSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullFourier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectNetwork

/-! # A network exponent computed by linear return

Use the complete weighted sum as input to the return map at full
precision. No equality with a separately specified exponent is
needed for the network projection. A comparison with global source
coefficients must use this particular exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observed_network (g u : PTm 2) (a : FamilyNetwork n)
    (b d D I R S U V F P T t Z H K c w y v C X : PTm n)
    (edges : a.edges = positiveGaps two a.r)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hT : Γ ⊢[PRAAx] le a.r d) (cut : Γ ⊢[PRAAx] lt d (pw a.p a.r))
    (hH : Γ ⊢[PRAAx] le one H)
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (norm : Γ ⊢[PRAAx] rem (H*w*(c*c)) a.p ≐ one) :
    let p := a.p
    let q := pw p (d+d)
    let L := volume a.Q b a.m
    let r := residueRelation q p F P
    let M := fourierForms q F P T Z H a.Q b a.m K c
    let W := fourierWeights H b a.m w
    let Y := observedSum g u q F P T d L M ((b*a.m)*H) W y v
    let Λ := returnedTable (coeffChain g projectBody) p F d a.r (pairT y (pairT p I))
      (inertTable p F r t a.r C X)
    (Γ ⊢[PRAAx] parameterPacket q p D I R S U V) →
    (Γ ⊢[PRAAx] le one F) → (Γ ⊢[PRAAx] lt P (pw q F)) →
    (Γ ⊢[PRAAx] separatedPowers q F P T Z H) →
    (Γ ⊢[PRAAx] linearReduction g q F q D y) →
    (Γ ⊢[PRAAx] correctionOrder u q F v) →
    (Γ ⊢[PRAAx] projectedTable u p F d v (inertSeries p F r t d C X)) →
    (Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ Y) := by
  intro p q L r M W Y Λ packet hF hP root lin low coeff
  have hq := packet.andE₂.andE₁
  have hd := packet.andE₂.andE₂.andE₁
  have hi := packet.andE₂.andE₂.andE₂.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have ord := return_support g u q F D P T d L M ((b*a.m)*H) W y v pos lin.andE₁ low
  refine projection_of_routed_sum a b D I d R S U V Λ Y hp perm packet
    ord.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂ ?_
  rw [edges] at labels ⊢
  have res := full_routes q p F P T t Z H a.Q b a.m K _ a.forward a.inverse a.r c w
    hq hp hd hF hP hH root perm labels inj norm
  have mat := full_fourier q p F P T t Z H a.Q b a.m K c hq hp.andE₁ hd hF hP
  have rows := full_rows u q p F P T t d L M _ _ v C X a.r hq hp hd hF hP hT cut mat coeff
  have hr := residue_relation_lt q p F P (le_trans Common.one_le_two hp.andE₁)
  exact project_return_sum g (liftedBody u) p q F D I r t d a.Q b a.m _ a.forward a.inverse _
    a.r _ W _ y _ hp pos hd hi hI hF hr perm res lin rows

#print axioms observed_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
