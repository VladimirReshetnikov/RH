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
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the coefficient vector first, multiply by the common degree
factor and then take the requested algebra coordinate. -/
def normalizedRead (p D d L F R S X V Y j l : PTm n) :=
  let q := pw p (d+d)
  let v := entry Y (FiniteSeries.wordIndex d L j d)
  entry (monicMul q F R S (degreeFactor q F R S X V D d) v) l

theorem normalized_read_congr (p D d L F R S X V Y Z j l : PTm n)
    (eq : Γ ⊢[PRAAx] Y ≐ Z) :
    Γ ⊢[PRAAx] normalizedRead p D d L F R S X V Y j l ≐
      normalizedRead p D d L F R S X V Z j l :=
  entry_congr (product_congr _ _ _ (.eqRefl _) (entry_congr eq (.eqRefl _))) (.eqRefl _)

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

#print axioms normalized_read_congr
#print axioms word_transfer_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
