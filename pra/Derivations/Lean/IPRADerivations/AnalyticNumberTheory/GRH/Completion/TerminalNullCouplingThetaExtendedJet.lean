import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSourceRetraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExtendedProjection

/-! # A determinant comparison using extended Fourier rows

All coefficients of the source series can be read in one
extension. The original global integrality and coefficient
equalities remain inputs. The base exponent only enters the
network test and the comparison with the total lifted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {t : M.V}

def extendedJet (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b D I d : PTm 1) (G : PTm 2) : Prop :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f g π u : PTm 2) (R S U V Λ A J r s F P T Z W H x y z v C : PTm 1),
    let B := weightedSum u q J (wordLength d L) H W v
    coeffHom f q D R S q J r s x ∈ Ω ∧ coeffRetraction f g q D x z ∈ Ω ∧
    extendedEquations f π u a b D I d R S U V Λ A J F P T Z W H x y v ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (extendedRead f g a b d D J r s x z V C B j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)

theorem projected_jet_of_extended (a : FamilyNetwork 1) (b D I d : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M t) (perm : a.permutation ∈ theory M t)
    (jet : extendedJet a (theory M t) b D I d G) :
    projectedJet a (theory M t) b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨f,g,π,u,R,S,U,V,Λ,A,J,r,s,F,P,T,Z,W,H,x,y,z,v,C,hom,ret,data,read⟩ := jet.2 hd
  refine ⟨R,S,U,V,C,Λ,A,?_,?_⟩
  · have ctx := prepend hp (prepend perm (prepend data (by simp [Uses] : Uses (theory M t) [])))
    exact close (maximal M t) ctx (projection_of_extended f π u a b D I d R S U V Λ A J F P T Z W H
      x y v (item ctx 0) (item ctx 1) (item ctx 2))
  intro j l w hl
  have ctx := prepend hom (prepend ret (prepend data (prepend w (prepend (read j l w hl)
    (by simp [Uses] : Uses (theory M t) [])))))
  refine close (maximal M t) ctx ?_
  have eqs : _ ⊢[PRAAx] extendedEquations f π u a b D I d R S U V Λ A J F P T Z W H x y v :=
    item ctx 2
  unfold extendedEquations at eqs
  dsimp only at eqs
  ipra_rcases eqs as ⟨packet,_,_,_,_,_,_,_,_,_,sum,_⟩
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have back := retract_source_read f g a b d D R S J r s x z V C A _ j l hq
    (item ctx 0) (item ctx 1) sum (item ctx 3)
  exact back.eqSymm.eqTrans (item ctx 4)

theorem comparison_of_extended_jet (a : FamilyNetwork 1) (gen : Generated M t)
    (b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M t)
    (perm : a.permutation ∈ theory M t) (hs : scales a.p D I C ∈ theory M t)
    (jet : extendedJet a (theory M t) b D I d G) :
    comparison a (theory M t) b D d G :=
  comparison_of_projected_jet a gen b D I C d G hp perm hs
    (projected_jet_of_extended a b D I d G hp perm jet)

#print axioms projected_jet_of_extended
#print axioms comparison_of_extended_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
