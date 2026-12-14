import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSum

/-! The finite sum over the original box equals the indicated coordinate of the computed vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)
open GaussianRationalFubini (rowBody row_entry)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

/-- One coordinate in the local algebra. Sum over the entire bounded box
and take the residue once. No source plan or filtered position occurs here. -/
def coefficient (b D d F R S X V W Λ j l : PTm 1) :=
  let U := volume a.Q b a.m
  let y := inputs a.p a.r d U a.edges
  let g := allIndices y (termBody a b D d F R S X V W Λ j l)
  rem (ap2 (sumF g) (horizon a.r d U) (pairT j (var 0))) (pw a.p (d+d))

theorem coefficient_eq (b D d F R S X V W Λ j l : PTm 1) (hl : Γ ⊢[PRAAx] lt l F) :
    let s := plan a b d F R S V W Λ
    let Z := s.numerators a.p D d F R S X
    Γ ⊢[PRAAx] entry (s.rawVector a b d j F Z) l ≐ coefficient a b D d F R S X V W Λ j l := by
  intro s Z
  refine (s.raw_coordinate a b d j F l Z hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  exact sum_selected a.p a.r d (volume a.Q b a.m) a.edges j
    (rowBody (s.rawMatrix a b d (SourcePlan.component Z l)))
    (termBody a b D d F R S X V W Λ j l) (read_row a b D d F R S X V W Λ j l)

#print axioms coefficient_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
