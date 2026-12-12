import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramCompletion

/-! Conjugating one sampled table changes neither the squared
covolume of its selected prefix nor the squared lengths of its
auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramSide

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantConjugation (determinant_conjugate)
open RationalArgmin (rationalEq rationalLE eq_le transitive)
open RationalGaussianEmbedding (rational_equal_of_embed)
open TerminalCrossStack (adjust)
open TerminalGramCompletion (side)
open TerminalGramConjugation (agrees row entry real)
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

theorem determinant (left : Bool) (A B b k r : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] scalarDet (weightedGram unitWeight A b r zero) r ≐
      adjust left (scalarDet (weightedGram unitWeight B b r zero) r) := by
  cases left
  · apply scalar_det_congr
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] with [e,hr]
    exact value_equal_of_code (entry false _ _ _ _ _ _ _ e hr hi hj)
  · apply Prf.eqSymm
    apply determinant_conjugate
    change Γ ⊢[PRAAx] agrees true (weightedGram unitWeight A b r zero)
      (weightedGram unitWeight B b r zero) r r
    unfold agrees row
    ipra_enter [hi,hj] with [e,hr]
    exact entry true _ _ _ _ _ _ _ e hr hi hj

theorem selected (left : Bool) (A B b k r : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] rationalEq (determinantValue unitWeight A b r zero)
      (determinantValue unitWeight B b r zero) := by
  have a := (weighted_gram_real_nonnegative unitWeight A b r zero hb).andE₁
  have d := (weighted_gram_real_nonnegative unitWeight B b r zero hb).andE₁
  exact rational_equal_of_embed _ _ (a.eqSymm.eqTrans ((determinant left A B b k r e hr).eqTrans
    ((TerminalGramConjugation.congr left d).eqTrans (real left _))))

theorem column (left : Bool) (A B b k j : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (diagonalValue unitWeight A b zero j)
      (diagonalValue unitWeight B b zero j) := by
  have a := weighted_gram_diagonal_value unitWeight A b k zero j hj
  have d := weighted_gram_diagonal_value unitWeight B b k zero j hj
  exact rational_equal_of_embed _ _ (a.eqSymm.eqTrans
    ((entry left A B b k k j j e (le_refl k) hj hj).eqTrans
      ((TerminalGramConjugation.congr left d).eqTrans (real left _))))

theorem transfer (left : Bool) (A B b k r L M : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) (h : Γ ⊢[PRAAx] side unitWeight B b k r zero L M) :
    Γ ⊢[PRAAx] side unitWeight A b k r zero L M := by
  refine .andI (transitive (eq_le (selected left A B b k r e hb hr)) h.andE₁) ?_
  have aux := h.andE₂
  unfold auxiliaryColumns
  ipra_enter [hj,hs] with [e,aux]
  ipra_scope j sh Δ shifting [A,B,b,k]
  ipra_specialize aux at j as bound with [hj,hs] using [auxiliaryColumns]
  exact transitive (eq_le (column left A' B' b' k' j e hj)) bound

#print axioms selected
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramSide
