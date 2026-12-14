import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSourceMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedJet

/-! # Return to the base after multiplying by the degree factor

The final coordinate is taken after the retraction. The order
of ramification D in the normalization is unchanged, irrespective
of the width J used to evaluate the exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extendedRead (f g : PTm 2) (a : FamilyNetwork n)
    (b d D J r s x y V W B j l : PTm n) :=
  let p := a.p
  let q := pw p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let X := inst2 f (MonicBasis.basis q D one) x
  let P := jetMap f N x (wordTable d L q D W)
  let Y := extendedSource p d L J r s X P B
  let H := degreeFactor q J r s X (inst2 f V x) D d
  entry (inst2 g (monicMul q J r s H (entry Y (FiniteSeries.wordIndex d L j d))) y) l

theorem retract_source_read (f g : PTm 2) (a : FamilyNetwork n)
    (b d D R S J r s x y V W A B j l : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw a.p (d+d)))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw a.p (d+d)) D R S (pw a.p (d+d)) J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw a.p (d+d)) D x y)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d (volume a.Q b a.m)) x A ≐ B)
    (wj : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) j d) :
    let X := MonicBasis.basis (pw a.p (d+d)) D one
    let Y := sourceJet a b d D R S W A
    Γ ⊢[PRAAx] extendedRead f g a b d D J r s x y V W B j l ≐
      normalizedRead a.p D d (volume a.Q b a.m) D R S X V Y j l := by
  intro X Y
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let N := wordLength d L
  let P := jetMap f N x (wordTable d L q D W)
  let T := extendedSource a.p d L J r s (inst2 f X x) P B
  let H := degreeFactor q D R S X V D d
  let C := degreeFactor q J r s (inst2 f X x) (inst2 f V x) D d
  have h : Γ ⊢[PRAAx] inst2 f H x ≐ C := map_degree_factor f q D R S J r s x X V D d hom
  have t : Γ ⊢[PRAAx] jetMap f N x Y ≐ T :=
    jet_map_source f a b d D R S J r s x W A B hq hom sum
  have hi := word_index_lt d L j d wj (le_refl d)
  have back := retract_product_at f g q D R S J r s x y N H Y C T
    (FiniteSeries.wordIndex d L j d) hq hom ret h t hi
  exact entry_congr back (.eqRefl l)

#print axioms retract_source_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
