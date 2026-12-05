import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthPackedSmithInput
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRemainder

/-! The literal row-major word compiler produces the exact canonical
matrix guard needed by the Smith calculation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPackedCanonical

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedSmithInput (packedSmithInput subst_packedSmithInput packed_smith_input_at)
open HeckeColengthRawResidueInput (rawInputDigit raw_input_vector_at)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smith_matrix_cells_index_at)

set_option autoImplicit false
set_option maxHeartbeats 690000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem packed_cell_canonical (P W n i j : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one (cell (packedSmithInput P W n n) i j) := by
  ipra_enter [hl] with [hQ, hi, hj]
  exact .andI (lt_congr ((entry_congr (packed_smith_input_at _ _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans
    (raw_input_vector_at _ _ _ (var 0) hl)).eqSymm (.eqRefl _) (rem_lt _ _ hQ)) (rem_one _)

/-- The exact original word layout automatically supplies the
canonical matrix bit for the full decoded square matrix. -/
theorem packed_smith_input_canonical (P W n : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (packedSmithInput P W n n) n ≐ one := by
  refine (smith_canonical_bit_reflect (modulus P) (width P) (packedSmithInput P W n n) n).iffMpr ?_
  ipra_enter [live] with [positive]
  have hn := (zero_or_succ (Syn.shift n)).orE
    (.botE _ (lt_irrefl (var 0) _ (lt_of_lt_of_le
      (lt_congr (.eqRefl _) ((congrMul Prf.hyp0 Prf.hyp0).eqTrans (mul_zero zero)) live.wk) (zero_le _))))
    (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _)))
  exact HeckeColengthSmithRemainder.divisible_row_congr _ _ one
    (smith_matrix_cells_index_at _ _ (var 0) live).eqSymm
    (packed_cell_canonical _ _ _ (quo (var 0) (Syn.shift n)) (rem (var 0) (Syn.shift n)) positive
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hn) live) (rem_lt _ _ hn))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPackedCanonical
