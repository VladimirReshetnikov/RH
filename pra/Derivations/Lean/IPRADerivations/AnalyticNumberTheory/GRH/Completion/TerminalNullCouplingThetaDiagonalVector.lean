import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSourceFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectedWords

/-! Read a single admissible term of the original coefficient from the graded diagonal. -/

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
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (labelRange substitutedExponent)
open MinorSubst (degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Contribution of one prefactor position and one ordered list.
Y is the series table of the prefactor, in degree blocks. -/
def diagonalVector (a : FamilyNetwork n) (b D d F R S X V Y Λ j L A B z k : PTm n) :=
  let q := pw a.p (d+d)
  let U := volume a.Q b a.m
  let idx := FiniteSeries.wordIndex d U
  let P := couplingWords a.p d a.Q b a.m a.edges a.forward A B L
  let h := couplingTotal a.p (chosenExponents a.edges A L) B L
  let r := gradedFrequency d U P h (idx z k) (idx j d)
  let H := degreeFactor q F R S X V D d
  let u := lambdaProduct q F R S Λ A B L
  let mul := monicMul q F R S
  scalarVector q F r (mul H (mul (entry Y (idx z k)) (piece a.p (d+d) F R S X d L u)))

theorem diagonal_vector_at (a : FamilyNetwork n) (b D d F R S X V Y Λ j l L A B z k : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F)) (hl : Γ ⊢[PRAAx] lt l F)
    (hz : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) z k)
    (h : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) B L + k ≐ d) :
    let q := pw a.p (d+d)
    let W := wordProjection d (volume a.Q b a.m) Y
    Γ ⊢[PRAAx] entry (diagonalVector a b D d F R S X V Y Λ j L A B z k) l ≐
      rem (contribution a b D d F R S X V W Λ j l L A B z) q := by
  intro q W
  have hk := le_congr (.eqRefl _) h (le_add_left k _)
  have wt := word_projection_read d (volume a.Q b a.m) Y z k hz hk
  refine .eqTrans ?_ (contribution_residue a b D d F R S X V W Λ j l L A B z hq hF hR hl)
  refine entry_congr ?_ (.eqRefl _)
  unfold diagonalVector W
  ipra_rw [wt,source_frequency a b d A B L z k j h] using [subst_scalarVector,subst_monicMul]

theorem diagonal_summand {Γ : List (Fm PTm 1)} (a : FamilyNetwork 1)
    (b D d F R S X V Y Λ j l L A B z k : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F)) (hl : Γ ⊢[PRAAx] lt l F)
    (hz : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) z k)
    (h : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) B L + k ≐ d) :
    let U := volume a.Q b a.m
    let W := wordProjection d U Y
    let i := tag a.r d U L (substitutedExponent A a.r L) (substitutedExponent B d L) z
    Γ ⊢[PRAAx] lt i (horizon a.r d U) ⋏
      (entry (diagonalVector a b D d F R S X V Y Λ j L A B z k) l ≐
        rem (summand a b D d F R S X V W Λ j l i) (pw a.p (d+d))) := by
  intro U W i
  have read := summand_at a b D d F R S X V W Λ j l L A B z k hp ha hz h
  exact .andI read.andE₁ ((diagonal_vector_at a b D d F R S X V Y Λ j l L A B z k hq hF hR hl hz h).eqTrans
    (congrAp2 remF read.andE₂.eqSymm (.eqRefl _)))

#print axioms diagonal_vector_at
#print axioms diagonal_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
