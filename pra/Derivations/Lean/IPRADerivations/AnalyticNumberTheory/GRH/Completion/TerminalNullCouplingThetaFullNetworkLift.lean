import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkLift
import IPRADerivations.Algebra.FiniteSeries.FullWordResidual

/-! # Lift the entire residue network in a different monic presentation

The projection compares vectors, so its support, normalization and
residue equality are independent of the multiplication relation used
to derive them. Compute the error with the actual parameter X in the
target algebra, which may have width larger than D. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_network_lift (a : FamilyNetwork n) (b d F P T J K Λ A D I R S X U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (proj : Γ ⊢[PRAAx] networkProjection a b F F d P T J K Λ A)
    (hi : Γ ⊢[PRAAx] le I D) :
    let q := pw a.p (d+d)
    let L := volume a.Q b a.m
    let B := couplingExponent a b d q F Λ
    let E := fullWordResidual q a.p F R S D I X V d L A B two
    (Γ ⊢[PRAAx] lt R (pw q F)) →
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F a.p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] wordLow d L q F E two) ∧ ∀ W : PTm n,
      Γ ⊢[PRAAx] perturbedJet a b I d F R S X W Λ E ≐
        extendedSource a.p d L F R S X (wordTable d L q F W) A := by
  intro q L B E hR root inv
  have packet := proj.andE₁
  have supp := proj.andE₂
  have hF := packet.andE₂.andE₂.andE₂.andE₁
  have pair := full_word_residual q a.p F R S D I X U V d L A B two packet.andE₂.andE₁
    (le_trans Common.one_le_two hp.andE₁) packet.andE₂.andE₂.andE₁ hF hR hi root inv supp.andE₁
    supp.andE₂.andE₁ supp.andE₂.andE₂.andE₁ (coupling_exponent_low a b d q F Λ hp perm)
    supp.andE₂.andE₂.andE₂
  exact ⟨pair.andE₁, fun W => source_congr _ _ _ _ _ _ _ _ _ _ pair.andE₂.eqSymm⟩

#print axioms full_network_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
