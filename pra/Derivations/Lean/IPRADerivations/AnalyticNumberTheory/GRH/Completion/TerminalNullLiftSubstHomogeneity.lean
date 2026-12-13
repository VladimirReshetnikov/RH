import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPreserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPure

/-! All terms retain their homogeneous degree when the total fits in the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem homogeneous_power (p F S H M d U i k : PTm n) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] homogeneous d U (power p F S H (linear M d U i) k) k := by
  ipra_induct_upto k using [subst_homogeneous,subst_power,subst_linear]
  · ipra_rw [power_zero] using [subst_homogeneous]
    exact homogeneous_initial _ _ _ _ _ _
  · ipra_step [ih,hj] with [room] using [subst_homogeneous,subst_power,subst_linear]
    ipra_scope j sh Δ shifting [p,F,S,H,M,d,U,i]
    have small := le_trans hj room
    have hd := le_trans (Common.one_le_succ _) small
    have last := homogeneous_linear M' d' U' i' hd
    have step : Δ ⊢[PRAAx] succ j ≐ j + one := by ipra_ring
    ipra_rw [power_succ,step] using [subst_homogeneous]
    exact homogeneous_product _ _ _ _ _ _ _ _ _ _ ih last (le_congr step (.eqRefl _) small)

theorem homogeneous_expansion (p F S H M d U A N : PTm n)
    (room : Γ ⊢[PRAAx] le (totalDegree A N) d) :
    Γ ⊢[PRAAx] homogeneous d U (expansion p F S H M d U A N) (totalDegree A N) := by
  ipra_induct_upto N using [subst_homogeneous,subst_expansion,totalDegree]
  · ipra_rw [expansion_zero,degree_zero] using [subst_homogeneous]
    exact homogeneous_initial _ _ _ _ _ _
  · ipra_step [ih,hi] with [room] using [subst_homogeneous,subst_expansion,totalDegree]
    ipra_scope i sh Δ shifting [p,F,S,H,M,d,U,A]
    have h := le_trans (degree_mono A' _ _ hi) room
    have step := le_congr (degree_succ A' i) (.eqRefl _) h
    have last := homogeneous_power p' F' S' H' M' d' U' i _ (le_trans (le_add_left _ _) step)
    ipra_rw [expansion_succ,degree_succ] using [subst_homogeneous]
    exact homogeneous_product _ _ _ _ _ _ _ _ _ _ ih last step

#print axioms homogeneous_power
#print axioms homogeneous_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
