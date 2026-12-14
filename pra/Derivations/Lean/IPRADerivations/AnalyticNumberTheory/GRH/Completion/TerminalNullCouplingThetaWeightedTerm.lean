import IPRADerivations.Algebra.FiniteSeries.WordTableProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBox

/-! Evaluate a selected weighted tuple and prefactor word in the original monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open MinorSubst (degreeWord)
open LeanProofs.IPRA.Foundations.BlockedSum (offset_block_at block_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The address calculation does not yet require the degree test.
When the test fails the graded count will supply a zero coefficient. -/
theorem weighted_term {Γ : List (Fm PTm 1)} (a : FamilyNetwork 1) (b D d F R S X V W Λ j l L E J z : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F))
    (wj : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) j d)
    (hE : Γ ⊢[PRAAx] lt E (pw a.r L)) :
    let q := pw a.p (d+d)
    let U := volume a.Q b a.m
    let N := wordLength d U
    let H := degreeFactor q F R S X V D d
    let t := FiniteSeries.wordIndex d U j d
    let Y := xiProduct a.p d a.Q b a.m a.edges a.forward Λ q F R S a.r L J E
    let T := jetPiece a.p (d+d) F R S X d N L Y
    let f := wordTermData d U q F R S W T
    let A := digitRows a.r L E
    let B := digitRows d L J
    let P := couplingWords a.p d a.Q b a.m a.edges a.forward A B L
    let h := couplingTotal a.p (chosenExponents a.edges A L) B L
    let u := lambdaProduct q F R S Λ A B L
    let v := FiniteSeries.wordIndex d U z (prefDegree d U z)
    let freq := gradedFrequency d U P h v t
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] jetRead q F R S H t l (inst2 wordTermBody z f) ≐
      entry (scalarVector q F freq (mul H (mul (entry W z) (piece a.p (d+d) F R S X d L u)))) l := by
  intro q U N H t Y T f A B P h u v freq mul
  have ht := word_index_lt _ _ _ _ wj (le_refl _)
  have list := xi_product_list a.p d a.Q b a.m a.edges a.forward a.inverse Λ q F R S
    a.r L J E hp perm hq hF hR hE
  have w := word_term_at (Γ := Γ) d U q F R S W T z
  have eq := w.eqTrans (jet_mul_congr q F R S N (.eqRefl _)
    (jet_piece_congr a.p (d+d) F R S X d N (.eqRefl L) list))
  refine (jet_read_congr _ _ _ _ _ _ _ eq).eqTrans ?_
  exact entry_congr (weighted_address a.p (d+d) F R S X d U L H v (entry W z) P u h t
    (le_trans Common.one_le_two hq) hF ht) (.eqRefl l)

#print axioms weighted_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
