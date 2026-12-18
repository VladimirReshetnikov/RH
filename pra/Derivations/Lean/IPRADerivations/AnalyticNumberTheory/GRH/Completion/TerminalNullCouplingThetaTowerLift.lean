import IPRADerivations.Algebra.FiniteSeries.TowerSourcePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom

/-! # The exponent correction of a routed network over the tower packet

`network_lift` computes the exponent correction over a parameter packet whose
generator is the parameter, which forces a residue field of degree one. Here the
packet is `(ℤ/q)[Y]/(f₀(Y)^D − pU)` with `q = p^(2d)` and the parameter is
`X = f₀(Y)`, so the residue field `𝔽_p[y]/(f₀)` has any degree.

`towerProjection` is the counterpart of `networkProjection`: the conditions on
the packet as statements on numbers and one inverse, the three conditions on
the exponent jet, and equality of its residue jet with that of the coupling
exponent. `tower_network_lift` returns the six conjuncts of `network_lift` in
the same order. It is `FiniteSeries.tower_source_packet` at `k = 2d` with the
coupling exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open MinorSubst (volume)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The relation of `(ℤ/q)[Y]/(f(Y)^D − pU)` at `q = p^(2d)`. -/
def towerRelation (a : FamilyNetwork n) (d F M f D U : PTm n) :=
  let q := pw a.p (d+d)
  generatorRelation q F (substitutionVector q F M f D (coeffScale q F a.p U))

/-- The parameter `X = f(Y)` of that packet; `c` is the degree of `f`. -/
def towerParameter (a : FamilyNetwork n) (d F M f D c S U : PTm n) :=
  let q := pw a.p (d+d)
  packedEval q F (towerRelation a d F M f D U) S (MonicBasis.basis q F one) (succ c) f

def towerProjection (a : FamilyNetwork n) (b F G M f D I E c S T U V d Λ P : PTm n) :=
  let p := a.p
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let R := generatorRelation q F (substitutionVector q F M f D (coeffScale q F p U))
  let r := generatorRelation p G (substitutionVector p G M f I (coeffZero p G))
  let x := pairT (pairT p F) (packedEvalData p G r T (MonicBasis.basis p G one) F)
  let B := wordTable d L q F (couplingExponent a b d q F Λ)
  le two F ⋏ (D * c ≐ F) ⋏ lt (succ F) M ⋏ le two G ⋏ (I * c ≐ G) ⋏ (I + E ≐ D) ⋏
    lt c M ⋏ (rem (entry f c) q ≐ one) ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift c) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift f) (var 0))) ⋏
    (coeffMul q F R S U V ≐ coeffUnit q F R S) ⋏
    jetSupport wordMask (pairT d L) q F N P ⋏
    jetVanish q F N P (FiniteSeries.wordBlock d L * two) ⋏
    (jetAdd q F N (jetZero q F N) P ≐ P) ⋏
    (jetMap (composeBody projectBody packedEvalBody) N x P ≐
      jetMap (composeBody projectBody packedEvalBody) N x B)

def towerResidual (a : FamilyNetwork n) (b F G M f D I E c S S₂ U V d Λ P : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  towerWordResidual a.p q F (towerRelation a d F M f D U) S S₂ M f c I E G V d L P
    (wordTable d L q F (couplingExponent a b d q F Λ))

theorem tower_network_lift (a : FamilyNetwork n) (b F G M f D I E c S T U V S₂ d W Λ P : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (hd : Γ ⊢[PRAAx] le one d)
    (proj : Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P) :
    let q := pw a.p (d+d)
    let L := volume a.Q b a.m
    let R := towerRelation a d F M f D U
    let X := towerParameter a d F M f D c S U
    let Ew := towerResidual a b F G M f D I E c S S₂ U V d Λ P
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (monicPower q F R S X D ≐ scalarVector q F a.p U) ⋏
      (monicMul q F R S U V ≐ unit (monicPacket q F R S)) ⋏
      wordLow d L q F Ew two ⋏
      (perturbedJet a b I d F R S X W Λ Ew ≐
        extendedSource a.p d L F R S X (wordTable d L q F W) P) := by
  intro q L R X Ew
  unfold towerProjection at proj
  dsimp only at proj
  ipra_rcases proj as ⟨hF,hFD,size,hG,hGI,hIE,hcM,lead,high,inv,supp,low,norm,same⟩
  exact tower_source_packet a.p (d+d) F G M f D I E c S T U V S₂ d L P
    (couplingExponent a b d q F Λ) W (d+d) (quo d two)
    hp.andE₁ (le_trans hd (le_add_right d d)) hF hFD size hG hGI hIE hcM lead high inv supp low norm
    (coupling_exponent_low a b d _ _ Λ hp perm) same

#print axioms tower_network_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
