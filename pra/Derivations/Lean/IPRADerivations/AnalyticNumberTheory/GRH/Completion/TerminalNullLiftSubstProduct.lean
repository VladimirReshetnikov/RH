import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSparse

/-! Multiply sparse lists by forming all pairs, with the right factor indexing blocks. -/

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

def pairTerm (p F S H P Q i j : PTm n) :=
  pairT (exponent Q j + exponent P i) (liftMul p F S H (vector Q j) (vector P i))
ipra_subst pairTerm [subst_vector,subst_exponent,subst_liftMul]

def productBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let P := fstT v
  let Q := sndT v
  pairTerm (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    P Q (rem (var 0) (count P)) (quo (var 0) (count P))

def product (p F S H P Q : PTm n) :=
  make productBody (count P * count Q) (params p F S H P Q)
ipra_subst product [subst_count,subst_make,subst_params]

theorem product_count (p F S H P Q : PTm n) :
    Γ ⊢[PRAAx] count (product p F S H P Q) ≐ count P * count Q :=
  count_make _ _ _

theorem product_term (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] term (product p F S H P Q) (count P*j+i) ≐ pairTerm p F S H P Q i j := by
  have h := lt_congr (congrAdd (mul_comm _ _) (.eqRefl i)) (mul_comm _ _) (Order.mul_add_lt_mul hj hi)
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have split := div_mod_unique_at pos (.eqRefl (count P*j+i)) hi
  refine (term_make productBody _ _ _ h).eqTrans ?_
  ipra_eval [params,productBody,subst_pairTerm,subst_count]
  ipra_rw [split.andE₁,split.andE₂] using [subst_pairTerm]

theorem product_exponent (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] exponent (product p F S H P Q) (count P*j+i) ≐ exponent Q j + exponent P i :=
  (congrFst (product_term p F S H P Q i j hi hj)).eqTrans (fst_pair _ _)

theorem product_vector (p F S H P Q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] vector (product p F S H P Q) (count P*j+i) ≐
      liftMul p F S H (vector Q j) (vector P i) :=
  (congrSnd (product_term p F S H P Q i j hi hj)).eqTrans (snd_pair _ _)

#print axioms product_count
#print axioms product_term
#print axioms product_exponent
#print axioms product_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
