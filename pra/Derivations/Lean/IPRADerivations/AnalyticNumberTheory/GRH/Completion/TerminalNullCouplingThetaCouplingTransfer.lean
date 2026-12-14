import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectedWords

/-! Absorb the perturbation for the actual finite sum of routed coupling powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The monic residue table of the coupling exponent for the network. -/
def couplingExponent (a : FamilyNetwork n) (b d q F Λ : PTm n) :=
  xiWords a.p d a.Q b a.m a.edges a.forward Λ q F a.r

theorem coupling_exponent_low (a : FamilyNetwork n) (b d q F Λ : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) :
    Γ ⊢[PRAAx] wordLow d (volume a.Q b a.m) q F (couplingExponent a b d q F Λ) two :=
  xi_words_low _ _ _ _ _ _ _ _ _ _ _ _ hp perm

theorem coupling_transfer (a : FamilyNetwork n) (b k F R S X U D I C d W Λ E : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] scales a.p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw a.p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw a.p k) F R S X D ≐ scalarVector (pw a.p k) F a.p U)
    (low : Γ ⊢[PRAAx] wordLow d (volume a.Q b a.m) (pw a.p k) F E two) :
    let q := pw a.p k
    let L := volume a.Q b a.m
    let N := wordLength d L
    let J := wordTable d L q F
    let M := fun t => jetExponential a.p k F R S X d N t (quo d two)
    let A := J (couplingExponent a b d q F Λ)
    let B := jetPerturbation a.p k F R S X I N (J E)
    let W' := correctedWords a.p k F R S X U C d L W E
    Γ ⊢[PRAAx] jetMul q F R S N (J W) (M (jetAdd q F N A B)) ≐
      jetMul q F R S N (J W') (M A) :=
  raw_transfer_prefactor a.p k F R S X U D I C d _ W _ E hp hs hq hF hR root
    (coupling_exponent_low a b d _ _ Λ hp perm) low

#print axioms coupling_exponent_low
#print axioms coupling_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
