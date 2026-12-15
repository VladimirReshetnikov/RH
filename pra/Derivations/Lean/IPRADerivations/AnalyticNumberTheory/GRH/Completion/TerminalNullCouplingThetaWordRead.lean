import IPRADerivations.Algebra.FiniteSeries.NormalizedWordRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue

/-! Read the normalized coordinate of both computed jets at the packed degree-d address.
The corrected prefactor is an entire plain table determined before choosing a word. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Specialize the finite series read to the theta coefficient instance. -/
abbrev normalizedRead (p D d L F R S X V Y j l : PTm n) :=
  FiniteSeries.WordRead.normalizedRead p D d L F R S X V Y j l

export FiniteSeries.WordRead (normalized_read_congr normalized_read_of_entry)

/-- W and Λ are plain tables for the existing decoder. -/
def exponentialJet (a : FamilyNetwork n) (b d F R S X W Λ : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let J := wordTable d L q F
  let A := J (couplingExponent a b d q F Λ)
  jetMul q F R S N (J W) (jetExponential a.p (d+d) F R S X d N A (quo d two))

/-- The residual is inside the exponential before the correction. -/
def perturbedJet (a : FamilyNetwork n) (b I d F R S X W Λ E : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let J := wordTable d L q F
  let A := J (couplingExponent a b d q F Λ)
  let B := jetPerturbation a.p (d+d) F R S X I N (J E)
  jetMul q F R S N (J W) (jetExponential a.p (d+d) F R S X d N (jetAdd q F N A B) (quo d two))

theorem word_transfer_read (a : FamilyNetwork n) (b D I C d F R S X U V W Λ E j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] scales a.p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F))
    (root : Γ ⊢[PRAAx] monicPower (pw a.p (d+d)) F R S X D ≐ scalarVector (pw a.p (d+d)) F a.p U)
    (low : Γ ⊢[PRAAx] wordLow d (volume a.Q b a.m) (pw a.p (d+d)) F E two) :
    let L := volume a.Q b a.m
    let W' := correctedWords a.p (d+d) F R S X U C d L W E
    let read := normalizedRead a.p D d L F R S X V
    Γ ⊢[PRAAx] read (perturbedJet a b I d F R S X W Λ E) j l ≐
      read (exponentialJet a b d F R S X W' Λ) j l :=
  normalized_read_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (coupling_transfer a b (d+d) F R S X U D I C d W Λ E hp perm hs hq hF hR root low)

#print axioms word_transfer_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
