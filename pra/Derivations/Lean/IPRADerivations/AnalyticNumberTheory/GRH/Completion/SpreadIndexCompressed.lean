import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalCompressedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexProgramChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueGram

/-! # Short stacks for the same determinant action

Reduce each entry first. This leaves room to multiply the table by a
change of basis of degree d even if the input already used degree 2d. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open RationalScalarRows (compressedTable compressed_at compress_evaluation same_reduction rows subst_rows)
open TerminalCorrectedGram (Data)
open TerminalIndexResidues (entries line image gram_actions)
open TerminalIndexSplit (changed)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compressed_cell (F m A h k d i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image (rows F m) m (cell (pad (compressedTable F m A h k (d+d) d) d h k) i j) (d+d) ≐
      image (rows F m) m (cell A i j) (d+d) := by
  refine same_reduction (polynomial (rows F m) m) m (coefficients (cell A i j) (succ (d+d))) (d+d)
    (coefficients _ (succ (d+d))) (d+d) hm (monic_length _ _ _) (monic_head _ _ _) (coefficients_length _ _) ?_
  ipra_enter with [hm,hd,hi,hj]
  exact (padded _ _ _ _ _ _ _ hi hj).eqTrans
    ((TerminalCrossPolynomial.congr (compressed_at _ _ _ _ _ _ _ _ _ hi hj)).eqTrans
      (compress_evaluation _ _ _ _ _ _ hm hd))

theorem compressed_entries (F m A h k e d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hw : Γ ⊢[PRAAx] e ≐ d+d) :
    Γ ⊢[PRAAx] entries (rows F m) m (pad (compressedTable F m A h k e d) d h k) A e h k := by
  ipra_rw [hw]
  unfold entries line
  ipra_enter [hi,hj] with [hm,hd]
  exact compressed_cell _ _ _ _ _ _ _ _ hm hd hi hj

def shortened (a : Data n) (A d : PTm n) :=
  compressedTable a.modulus a.degree A a.rowCount a.columnCount a.entryDegree d

theorem compressed_action (a : Data n) (A B d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) :
    Γ ⊢[PRAAx] same (action a.F (twisted a (shortened a A d) (shortened a B d) d).D a.degree)
      (action a.F (changed a A B).D a.degree) a.degree :=
  gram_actions a _ _ A B hm (compressed_entries _ _ A _ _ _ _ hm hd hw)
    (compressed_entries _ _ B _ _ _ _ hm hd hw)

#print axioms compressed_entries
#print axioms compressed_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
