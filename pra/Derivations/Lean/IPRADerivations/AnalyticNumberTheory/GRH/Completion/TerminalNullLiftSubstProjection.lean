import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMatrix

/-! Read the same coefficient row from the vector matrix at every coordinate. -/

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

theorem projected_at (p F S H M d U N l : PTm 1) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (VectorGrid.projection (matrix p F S H M d U N) l)) j (pairT i x) ≐
      entry (coeff (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x)
        (expanded (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 M x)
          (inst1 d x) (inst1 U x) (inst1 N x) i) j) (inst1 l x) := by
  refine (VectorGrid.read_row _ _ _ _).eqTrans ?_
  rw [VectorGrid.projection_at,matrix_at]
  exact .eqRefl _

theorem projected_row {Δ : List (Fm PTm 1)} (p F S H M d U N l i J : PTm 1) :
    let q := pw p (succ H)
    let B := matrix p F S H M d U N
    let P := expanded p F S H M d U N i
    Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      inst2 (rowB (VectorGrid.projection B l)) (var 0) (Syn.shift (pairT i (var 0))) ≐
        entry (coeff (Syn.shift q) (Syn.shift F) (Syn.shift P) (var 0)) (Syn.shift l)) := by
  intro q B P
  unfold q P
  ipra_enter [_hj] using [subst_expanded]
  let Ω := lt (var 0) (Syn.shift J) :: Δ.map Fm.shift
  have ev (t : PTm 1) : inst1 t (Syn.shift (var 0)) = Syn.shift t := by
    have h := congrArg (fun u : PTm 1 => Syn.shift u) (slot_inst t)
    simpa only [Syn.shift,subst_inst1] using h
  have read := projected_at (Γ := Ω) p F S H M d U N l (Syn.shift i) (var 0) (Syn.shift (var 0))
  simp only [ev] at read
  simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one,B,pw,Ω] using read


#print axioms projected_at
#print axioms projected_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
