import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceMatrix

/-! A product cell equals the literal sum of the vector products,
including the packed zero vector for an empty row. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProductFold (matrixCellSum subst_matrixCellSum
  matrix_product_dims_cell_sum_at)
open HeckeColengthResidueVectorSumFold (residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_sum (P C U X m i j Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hz : ∃ (f : PTm 2) (x : PTm n), Z = sequence f (width P) x)
    (eq : Γ ⊢[PRAAx] matrixCellSum P C U X m i j ≐ Z) :
    Γ ⊢[PRAAx] rowDot P C U X m i j ≐ matrixCellSum P C U X m i j := by
  refine Prf.eqTrans (dot_packed_eq _ _ _ _ _ _ _ Z hz ?_) eq.eqSymm
  unfold agrees
  ipra_enter [hl] with [hq,eq] using [subst_rowDot,subst_matrixCellSum,subst_entry,width,modulus]
  exact (matrix_product_dims_cell_sum_at _ _ _ _ _ _ _ _ _ _ hq (le_refl _) (le_refl _) hl).eqTrans
    (entry_congr eq (.eqRefl _))

theorem row_as_sum (P C U X m i j : PTm n) (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] rowDot P C U X m i j ≐ matrixCellSum P C U X m i j := by
  ipra_cases (zero_or_succ m) as [z,pos] with [hq]
  · ipra_rw [z] using [subst_rowDot,subst_matrixCellSum]
    refine packed_sum P C U X zero i j _ hq ?_ (residue_vector_sum_fold_zero _ _ _ _)
    exact ⟨_,_,rfl⟩
  · ipra_rw [pos] using [subst_rowDot,subst_matrixCellSum]
    refine packed_sum P C U X _ i j _ hq ?_ (residue_vector_sum_fold_succ _ _ _ _ _)
    exact ⟨_,_,rfl⟩

#print axioms packed_sum
#print axioms row_as_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
