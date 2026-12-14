import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkLift

/-! Normalize the homogeneously cleared source at the original precision.

The calculation uses the support and vanishing already supplied by
the projected network. The same prefactor, exponent and inverse are
used for both coefficient reads. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open MinorSubst (volume degreeWord)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedSource (a : FamilyNetwork n) (b d D R S W A : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  clearedProduct a.p (d+d) D R S (MonicBasis.basis q D one) d L W A (quo d two)

theorem cleared_source_read (a : FamilyNetwork n) (b D I d R S U V Λ W A j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (proj : Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ A)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) j d) :
    let X := MonicBasis.basis (pw a.p (d+d)) D one
    let read := fun Y => normalizedRead a.p D d (volume a.Q b a.m) D R S X V Y j l
    Γ ⊢[PRAAx] read (sourceJet a b d D R S W A) ≐ read (clearedSource a b d D R S W A) := by
  intro X read
  unfold networkProjection at proj
  dsimp only at proj
  ipra_rcases proj as ⟨packet,supp,low,_,_⟩
  have hD := le_trans Common.one_le_two packet.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have top := cleared_product_top a.p (d+d) D R S X d (volume a.Q b a.m) W A (quo d two) j
    hp hD supp low w
  exact entry_congr (product_congr _ _ _ (.eqRefl _) top) (.eqRefl _)

#print axioms cleared_source_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
