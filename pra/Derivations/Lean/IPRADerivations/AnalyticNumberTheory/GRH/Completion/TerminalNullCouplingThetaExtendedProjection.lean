import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldProjection
import IPRADerivations.Algebra.FiniteSeries.ReductionComposite

/-! # Resolve Fourier rows before projecting to the base

Extend A by f. Each original row is evaluated at width J and
reduced by the linear map π to a form over the full field of
width F. Only their weighted sum must be the image of A.
The projection to width I comes after the Fourier contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Algebra
open Primes (prime)
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extendedRows (π u : PTm 2) (p F P T d L E Λ r M H y v : PTm n) :=
  let N := wordLength d L
  let w := FiniteSeries.familyData p F P T N L M (variableTable p F d L) E Λ r d
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    jetMap π (Syn.shift N) (Syn.shift y) (inst2 u (var 0) (Syn.shift v)) ≐
      inst2 formSeriesBody (var 0) (Syn.shift w))

def extendedEquations (f π u : PTm 2) (a : FamilyNetwork n)
    (b D I d R S U V Λ A J F P T M W H x y v : PTm n) :=
  let p := a.p
  let q := pw p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  parameterPacket q p D I R S U V ⋏
    jetSupport wordMask (pairT d L) q D N A ⋏
    jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
    (jetAdd q D N (jetZero q D N) A ≐ A) ⋏
    le I F ⋏ lt P (pw p F) ⋏
    gramRoutes p F P T a.Q b a.m a.edges a.forward a.r M W H ⋏
    reductionComposite f π projectBody x y (pairT p I) ⋏
    additiveReduction π q J p F y ⋏ scaleFamily π q J p F y ⋏
    (jetMap f N x A ≐ weightedSum u q J N H W v) ⋏
    extendedRows π u p F P T d L a.edges Λ a.r M H y v

theorem projection_of_extended (f π u : PTm 2) (a : FamilyNetwork n)
    (b D I d R S U V Λ A J F P T M W H x y v : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (data : Γ ⊢[PRAAx] extendedEquations f π u a b D I d R S U V Λ A J F P T M W H x y v) :
    Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A := by
  unfold extendedEquations at data
  dsimp only at data
  ipra_rcases data as ⟨packet,supp,low,norm,hF,hP,res,comp,add,scal,sum,rows⟩
  have hi := packet.andE₂.andE₂.andE₂.andE₁
  let L := volume a.Q b a.m
  let N := wordLength d L
  let w := FiniteSeries.familyData a.p F P T N L M (variableTable a.p F d L) a.edges Λ a.r d
  have agree := weighted_sum_descent f π projectBody u formSeriesBody (pw a.p (d+d))
    J a.p F x y (pairT a.p I) N A H W v w comp add scal sum rows
  have main := shrink_resolution a.p F I P T d a.Q b a.m a.edges a.forward a.inverse Λ a.r M W H
    hp hi hF hP perm res
  exact projection_of_routed_sum a b D I d R S U V Λ A hp perm packet supp low norm
    (agree.eqTrans main)

#print axioms projection_of_extended

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
