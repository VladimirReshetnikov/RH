import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullNetworkLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaObservedNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.Algebra.FiniteSeries.CyclicEvaluation

/-! # Lift a cyclic trace without reducing the coefficient width

Compute the routed residue with the identity observation. The auxiliary
binomial relation only supplies the projection lemma for word tables.
The final lift uses the given relation and the given root X. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_cyclic_lift (u : PTm 2) (a : FamilyNetwork n)
    (b d F R S t Z H K c w v C Y D I X U V : PTm n)
    (edges : a.edges = positiveGaps two a.r)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hd : Γ ⊢[PRAAx] le one d) (cut : Γ ⊢[PRAAx] lt d (pw a.p a.r))
    (hF : Γ ⊢[PRAAx] le two F) (hi : Γ ⊢[PRAAx] le I D) (hH : Γ ⊢[PRAAx] le two H)
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (norm : Γ ⊢[PRAAx] rem (H*w*(c*c)) a.p ≐ one) :
    let p := a.p
    let q := pw p (d+d)
    let L := volume a.Q b a.m
    let r := residueRelation q p F R
    let A := tracedSum u q F R S d L a.Q H K c (b*a.m) w v
    (Γ ⊢[PRAAx] lt R (pw q F)) →
    (Γ ⊢[PRAAx] separatedPowers q F R S Z H) →
    (Γ ⊢[PRAAx] correctionOrder u q F v) →
    (Γ ⊢[PRAAx] projectedTable u p F d v (inertSeries p F r t d C Y)) →
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) →
    ∃ Λ E : PTm n, (Γ ⊢[PRAAx] wordLow d L q F E two) ∧ ∀ W : PTm n,
      Γ ⊢[PRAAx] perturbedJet a b I d F R S X W Λ E ≐
        extendedSource p d L F R S X (wordTable d L q F W) A := by
  intro p q L r A hR sep low coeff root inv
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have dim := le_trans Common.one_le_two hF
  have packet := MonicCoefficients.positive_packet p d F zero hp.andE₁ hd hF
  have lin := linear_reduction_of_hom (Γ := Γ) (var 0) q F R S q F R S zero
    (coeff_hom_identity _ _ _ _ _) (.allI (hom_scale_identity _ _ _ _))
  have observed := observed_network (var 0) u a b d F F _ _ _ _ F R S t Z H K c w zero v C Y
    edges hp perm cut (le_trans Common.one_le_two hH) labels inj norm packet dim hR sep lin low coeff
  have fit : Γ ⊢[PRAAx] le L (a.Q*(b*a.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  have ev := cyclic_evaluation u q F R S Z d L a.Q H K c (b*a.m) w v hq dim hR hH fit sep
  have tr := (jet_map_congr (var 0) (wordLength d L) zero ev).eqTrans (jet_map_identity_scale _ _ _ _ _ _)
  have proj := network_projection_congr a b F F d _ _ _ _ _ _ A tr observed
  have lift := full_network_lift a b d F _ _ _ _ _ A D I R S X U V hp perm proj hi hR root inv
  exact ⟨_, _, lift⟩

#print axioms full_cyclic_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
