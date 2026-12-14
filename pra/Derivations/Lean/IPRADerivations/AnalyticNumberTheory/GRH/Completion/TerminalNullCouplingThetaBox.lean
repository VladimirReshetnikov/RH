import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTagSummand
import IPRADerivations.Foundations.BlockedSum

/-! Split the coefficient into sums over lengths, powers, edges and prefactors. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.BlockedSum (flat_sum_eq_blocks)

local notation "C" => LeanProofs.IPRA.Foundations.BlockedSum.blockBody

variable {Γ : List (Fm PTm 1)}
variable (a : FamilyNetwork 1) (b D d F R S X V W Λ j l : PTm 1)

def boxBody :=
  let U := volume a.Q b a.m
  allIndices (inputs a.p a.r d U a.edges) (termBody a b D d F R S X V W Λ j l)

theorem coefficient_blocks :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    Γ ⊢[PRAAx] coefficient a b D d F R S X V W Λ j l ≐
      rem (ap2 (sumF (C (C (C f)))) (succ d)
        (pairT u (pairT e (pairT w y)))) (pw a.p (d+d)) := by
  intro f y w e u
  refine congrAp2 remF ?_ (.eqRefl _)
  exact (flat_sum_eq_blocks f w (e * (u * succ d)) y).eqTrans
    ((flat_sum_eq_blocks _ e (u * succ d) _).eqTrans (flat_sum_eq_blocks _ u (succ d) _))

#print axioms coefficient_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
