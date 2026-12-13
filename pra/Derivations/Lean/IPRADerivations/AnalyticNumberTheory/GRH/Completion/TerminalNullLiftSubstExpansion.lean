import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomial

/-! Expand the substituted monomial by a product of powers in the sparse list representation. -/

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

def append (p F S H M d U A i P : PTm n) :=
  product p F S H P (power p F S H (linear M d U i) (entry A i))
ipra_subst append [subst_product,subst_power,subst_linear,subst_entry]

def appendBody : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  let r := sndT v
  append (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) (fstT (fstT r)) (sndT (fstT r)) (sndT r) (var 0) (var 1)

def expansion (p F S H M d U A N : PTm n) :=
  ap2 (rec2 start appendBody) N (params p F S H M (pairT (pairT d U) A))
ipra_subst expansion [subst_params]

theorem expansion_zero (p F S H M d U A : PTm n) :
    Γ ⊢[PRAAx] expansion p F S H M d U A zero ≐ initial p F S H := by
  refine (rec2_zero start appendBody _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (params p F S H M (pairT (pairT d U) A)) ≐ _
  ipra_eval [inst1,start,params,subst_initial]

theorem expansion_succ (p F S H M d U A i : PTm n) :
    Γ ⊢[PRAAx] expansion p F S H M d U A (succ i) ≐
      product p F S H (expansion p F S H M d U A i)
        (power p F S H (linear M d U i) (entry A i)) := by
  refine (rec2_succ start appendBody i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 appendBody i (expansion p F S H M d U A i)
    (params p F S H M (pairT (pairT d U) A)) ≐ append p F S H M d U A i (expansion p F S H M d U A i)
  ipra_eval [appendBody,params,subst_append]

#print axioms expansion_zero
#print axioms expansion_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
