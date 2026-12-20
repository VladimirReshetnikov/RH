import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalTwoBlockProduct

/-! # Hadamard for the original short columns and their auxiliary completion

Apply the per-column bound with a cap that changes once, at column `r`.
The two constant blocks give the powers of the original caps. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramPivotOrder (determinantValue)
open GaussianPositiveRealArithmetic (sign sign_congr subst_sign)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply)
open RationalScalarPowerGaussianEmbedding (power)
open RationalTwoBlockProduct (body data subst_data before after)
open RowGramColumnHadamard (columnCaps nonnegCaps column_weighted_gram_hadamard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortColumns (w : PTm 2) (A b r x L : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift r) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)) (Syn.shift L))

def auxiliaryColumns (w : PTm 2) (A b N r x M : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift r) (var 0) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)) (Syn.shift M))

ipra_subst shortColumns [subst_lt, subst_rationalLE, subst_diagonalValue, Syn.subst_shift, Syn.shift_subst]
ipra_subst auxiliaryColumns [subst_lt, subst_le, subst_rationalLE, subst_diagonalValue, Syn.subst_shift, Syn.shift_subst]

/-- Bound the exact weighted Gram determinant of the completion by the
two original squared column caps with their literal multiplicities. -/
theorem mixed_weighted_gram_hadamard (w : PTm 2) (A b N r x L M : PTm n)
    (hr : Γ ⊢[PRAAx] le r N) (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (short : Γ ⊢[PRAAx] shortColumns w A b r x L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w A b N r x M) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (multiply (power L r) (power M (monus N r))) := by
  refine rationalLE_congr (.eqRefl _) (RationalTwoBlockProduct.split r L M N hr)
    (column_weighted_gram_hadamard w body A b N x (data r L M) ?_ ?_)
  · unfold nonnegCaps
    ipra_enter [_hi] with [hL,hM] using [subst_data,subst_sign]
    ipra_rcases lt_or_le (var 0) (Syn.shift r) as h | h with [hL,hM]
    · exact sign_congr (before _ _ h).eqSymm hL
    · exact sign_congr (after _ _ h).eqSymm hM
  · unfold columnCaps
    ipra_enter [hi] with [short,aux] using [subst_data,subst_shortColumns,subst_auxiliaryColumns]
    ipra_rcases lt_or_le (var 0) (Syn.shift r) as h | h with [short,aux,hi]
    · simp only [Syn.shift] at h
      refine rationalLE_congr (.eqRefl _) (before _ _ h).eqSymm ?_
      ipra_elim short at (var 0) with [h] using [shortColumns,subst_diagonalValue,subst_rationalLE]
    · simp only [Syn.shift] at h
      refine rationalLE_congr (.eqRefl _) (after _ _ h).eqSymm ?_
      ipra_elim aux at (var 0) with [hi,h] using [auxiliaryColumns,subst_diagonalValue,subst_rationalLE]

#print axioms mixed_weighted_gram_hadamard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramMixedHadamard
