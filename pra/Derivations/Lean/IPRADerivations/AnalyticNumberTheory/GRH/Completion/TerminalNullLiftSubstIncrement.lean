import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPair

/-! A sparse term contributes its vector with the weight of its exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem delta_weight (w : PTm 2) (c x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB w) j (pairT c x) ≐ eqb c j * inst2 w j x := by
  rw [inst2_dB]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl j)) (congrInst2 w (.eqRefl j) (snd_pair _ _))

theorem pairing_zero (w : PTm 2) (P l x J : PTm n) :
    Γ ⊢[PRAAx] pairing w P l x zero J ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hj]
  exact (paired_at _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right (partial_zero _ _ _))

theorem pairing_succ (w : PTm 2) (P l x i J : PTm n) (h : Γ ⊢[PRAAx] lt (exponent P i) J) :
    Γ ⊢[PRAAx] pairing w P l x (succ i) J ≐
      pairing w P l x i J + inst2 w (exponent P i) x * entry (vector P i) l := by
  have eq := sum_delta w (x := x) h
  refine Prf.eqTrans ?_ (congrAdd (.eqRefl _) ((congrMul (.eqRefl (entry (vector P i) l)) eq).eqTrans
    (mul_comm _ _)))
  unfold pairing
  ipra_sum_lin on J [_hj] using [subst_exponent,subst_vector,subst_entry]
  ipra_rw [paired_at,paired_at,partial_succ,delta_weight]
  ipra_ring

theorem lookup_coordinate (w : PTm 2) (P x i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody (lookup w) vectors) i (pairT (pairT P x) l) ≐
      inst2 w (exponent P i) x * entry (vector P i) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul (lookup_at _ _ _ _) (entry_congr (vector_at _ _ _) (.eqRefl _)))

theorem pairing_prefix (w : PTm 2) (P l x m J R : PTm n) (hm : Γ ⊢[PRAAx] le m (count P))
    (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J) :
    Γ ⊢[PRAAx] pairing w P l x m J ≐
      ap2 (sumF (coordinateBody (lookup w) vectors)) m (pairT (pairT P x) l) := by
  ipra_induct_upto m using [subst_pairing]
  · exact (pairing_zero _ _ _ _ _).eqTrans (sum_zero _ _).eqSymm
  · ipra_step [ih,hi] with [hm,h,hJ] using [subst_bounded,subst_count,subst_pairing]
    have small := lt_of_le_of_lt (bound_at _ _ _ h (lt_of_lt_of_le hi hm)) hJ
    exact (pairing_succ w _ _ _ _ _ small).eqTrans
      ((congrAdd ih (lookup_coordinate w _ _ _ _).eqSymm).eqTrans (sum_succ' _ _ _).eqSymm)

#print axioms delta_weight
#print axioms pairing_zero
#print axioms pairing_succ
#print axioms lookup_coordinate
#print axioms pairing_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
