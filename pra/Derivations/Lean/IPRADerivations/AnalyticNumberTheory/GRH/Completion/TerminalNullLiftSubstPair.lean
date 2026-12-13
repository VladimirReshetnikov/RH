import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSlot

/-! Pair a coefficient row with arbitrary weights by reading each weight at its original exponent. -/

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

def lookup (w : PTm 2) : PTm 2 :=
  inst2 w (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

def paired (w : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  inst2 w (var 0) (sndT v) * partialSum (fstT u) (sndT u) (fstT v) (var 0)

def pairing (w : PTm 2) (P l x m J : PTm n) :=
  ap2 (sumF (paired w)) J (pairT (pairT P l) (pairT m x))
ipra_subst pairing

theorem lookup_at (w : PTm 2) (P x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lookup w) i (pairT P x) ≐ inst2 w (exponent P i) x := by
  rw [inst2]
  simp only [lookup,subst_inst2,subst_exponent,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine congrInst2 w ?_ (snd_pair _ _)
  ipra_rw [fst_pair] using [subst_exponent]

theorem paired_at (w : PTm 2) (P l m x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (paired w) j (pairT (pairT P l) (pairT m x)) ≐
      inst2 w j x * partialSum P l m j := by
  ipra_eval [paired,subst_inst2,subst_partialSum]
  exact congrMul (congrInst2 w (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))) (.eqRefl _)

#print axioms lookup_at
#print axioms paired_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
