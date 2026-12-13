import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCoefficients

/-! Each added term contributes its value exactly once in the group for its exponent. -/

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

def combined : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  partialSum (fstT u) (sndT u) (fstT v) (var 0) * pw (sndT v) (var 0)

def grouped (P l z m J : PTm n) :=
  ap2 (sumF combined) J (pairT (pairT P l) (pairT m z))
ipra_subst grouped

theorem combined_at (P l m z j : PTm n) :
    Γ ⊢[PRAAx] inst2 combined j (pairT (pairT P l) (pairT m z)) ≐
      partialSum P l m j * pw z j := by
  ipra_eval [combined,subst_partialSum]

theorem grouped_zero (P l z J : PTm n) :
    Γ ⊢[PRAAx] grouped P l z zero J ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hj]
  exact (combined_at _ _ _ _ _).eqTrans (mul_eq_zero_of_left (partial_zero _ _ _))

def powerTerm : PTm 2 := pw (fstT (var 1)) (var 0) * sndT (var 1)

theorem power_term_at (z y j : PTm n) :
    Γ ⊢[PRAAx] inst2 powerTerm j (pairT z y) ≐ pw z j * y := by
  ipra_eval [powerTerm]

theorem delta_at (z c y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB powerTerm) j (pairT c (pairT z y)) ≐ eqb c j * (pw z j * y) := by
  rw [inst2_dB]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl j))
    ((congrInst2 powerTerm (.eqRefl j) (snd_pair _ _)).eqTrans (power_term_at _ _ _))

theorem grouped_succ (P l z i J : PTm n) (h : Γ ⊢[PRAAx] lt (exponent P i) J) :
    Γ ⊢[PRAAx] grouped P l z (succ i) J ≐
      grouped P l z i J + pw z (exponent P i) * entry (vector P i) l := by
  have eq := (sum_delta powerTerm (x := pairT z (entry (vector P i) l)) h).eqTrans (power_term_at _ _ _)
  refine Prf.eqTrans ?_ (congrAdd (.eqRefl _) eq)
  unfold grouped
  ipra_sum_lin on J [_hj] using [subst_exponent,subst_vector,subst_entry]
  ipra_rw [combined_at,combined_at,partial_succ,delta_at]
  ipra_ring

#print axioms combined_at
#print axioms grouped_zero
#print axioms power_term_at
#print axioms delta_at
#print axioms grouped_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
