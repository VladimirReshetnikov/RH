import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstContraction

/-! The cleared jet row is the direct weighted sum over the uncollected expansion. -/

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

theorem fixed_row (p F S H M d U N i J : PTm 1) {Δ : List (Fm PTm 1)} :
    Δ ⊢[PRAAx] reads (VectorJet.fixedRow (matrix p F S H M d U N) i) (pw p (succ H))
      F (expanded p F S H M d U N i) (var 0) J := by
  unfold reads
  refine .allI (.impI ?_)
  rw [VectorJet.fixed_row_at,matrix_at]
  have ev (t : PTm 1) : inst1 t (Syn.shift (var 0)) = Syn.shift t := by
    have h := congrArg (fun u : PTm 1 => Syn.shift u) (slot_inst t)
    simpa only [Syn.shift,subst_inst1] using h
  simp only [ev]
  simp only [Syn.shift,subst_expanded,pw,subst_ap2,PTm.subst_succ]
  exact .eqRefl _

def pulled (p F S H M d U N i k J : PTm 1) (A : PTm 2) :=
  action (VectorJet.factors A p k J) (pw p k) F (expanded p F S H M d U N i) (var 0)

theorem row_vector {Δ : List (Fm PTm 1)} (p F S H M d U N i k J : PTm 1) (A : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) (hk : Δ ⊢[PRAAx] le k (succ H))
    (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    Δ ⊢[PRAAx] VectorJet.rowVector p k F A (matrix p F S H M d U N) J i ≐
      pulled p F S H M d U N i k J A :=
  pair_collected _ _ _ _ _ _ _ _ _ _ hp hk (uniform p F S H M d U i N) hJ
    (fixed_row p F S H M d U N i J)

#print axioms fixed_row
#print axioms row_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
