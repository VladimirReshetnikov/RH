import IPRADerivations.Algebra.FiniteSeries.SourceMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWordRead
import IPRADerivations.Algebra.FiniteSeries.MonicWordResidual

/-! Compute the exponent correction for a routed network at precision p^(2d).

Only the projected equality is needed to recover a single residual
table before selecting either a word or an algebra coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
export MonicCoefficients (wordResidual packet_word_residual)
open Primes (prime)
open MinorSubst (volume)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkProjection (a : FamilyNetwork n) (b D I d R S U V Λ A : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let B := wordTable d L q D (couplingExponent a b d q D Λ)
  parameterPacket q a.p D I R S U V ⋏
    jetSupport wordMask (pairT d L) q D N A ⋏
    jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
    (jetAdd q D N (jetZero q D N) A ≐ A) ⋏
    (projectJet a.p I N A ≐ projectJet a.p I N B)

theorem network_projection_congr (a : FamilyNetwork n) (b D I d R S U V Λ A B : PTm n)
    (eq : Γ ⊢[PRAAx] A ≐ B)
    (data : Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A) :
    Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ B := by
  unfold networkProjection at data ⊢
  dsimp only at data ⊢
  ipra_rcases data as ⟨packet,supp,low,norm,proj⟩
  refine .andI packet (.andI ?_ (.andI ?_ (.andI ?_ ?_)))
  · ipra_rw [← eq] using [subst_jetSupport]
    exact supp
  · ipra_rw [← eq] using [subst_jetVanish]
    exact low
  · exact (jet_add_congr _ _ _ (.eqRefl _) eq.eqSymm).eqTrans (norm.eqTrans eq)
  · exact (jet_map_congr projectBody _ _ eq.eqSymm).eqTrans proj

def networkResidual (a : FamilyNetwork n) (b D I d R S V Λ A : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let B := wordTable d L q D (couplingExponent a b d q D Λ)
  wordResidual q a.p D I R S V d L A B

/-- Exponential of the given packed exponent, before a main term is selected. -/
def sourceJet (a : FamilyNetwork n) (b d D R S W A : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  extendedSource a.p d L D R S (MonicBasis.basis q D one) (wordTable d L q D W) A

theorem network_lift (a : FamilyNetwork n) (b D I d R S U V W Λ A : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (proj : Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A) :
    let q := pw a.p (d+d)
    let X := MonicBasis.basis q D one
    let L := volume a.Q b a.m
    let E := networkResidual a b D I d R S V Λ A
    Γ ⊢[PRAAx] le one D ⋏ lt R (pw q D) ⋏
      (monicPower q D R S X D ≐ scalarVector q D a.p U) ⋏
      (monicMul q D R S U V ≐ unit (monicPacket q D R S)) ⋏
      wordLow d L q D E two ⋏
      (perturbedJet a b I d D R S X W Λ E ≐ sourceJet a b d D R S W A) := by
  unfold networkProjection at proj
  dsimp only at proj
  ipra_rcases proj as ⟨packet,supp,low,norm,same⟩
  have pair := packet_word_residual _ _ _ _ _ _ _ _ _ _ _ _ packet supp low norm
    (coupling_exponent_low a b d _ _ Λ hp perm) same
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,_,_,_,_,big,hR,_,root,inv⟩
  exact .andI (le_trans Common.one_le_two big) (.andI hR (.andI root (.andI inv
    (.andI pair.andE₁ (source_congr _ _ _ _ _ _ _ _ _ _ pair.andE₂.eqSymm)))))

#print axioms network_projection_congr
#print axioms network_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
