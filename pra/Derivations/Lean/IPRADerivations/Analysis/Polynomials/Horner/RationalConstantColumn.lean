import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnResidual
import IPRADerivations.Analysis.Polynomials.Horner.RationalMatrixEvaluation
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # A column of constant rational polynomials

Store the first column of a rational matrix at a common positive
width. Evaluation at any Gaussian rational recovers the embedded
column exactly. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual (close exact_close)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianMatrixColumn (column)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def constantBody : PTm 2 :=
  constantRow (cell (fstT (var 1)) (var 0) zero) (sndT (var 1))

def constantColumn (A b m : PTm n) := sequence constantBody b (pairT A m)

ipra_subst constantColumn [subst_sequence,subst_pairT]

theorem constantColumn_length (A b m : PTm n) :
    Γ ⊢[PRAAx] length (constantColumn A b m) ≐ b :=
  sequence_length _ _ _

theorem constantColumn_at (A b m i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] entry (constantColumn A b m) i ≐ constantRow (cell A i zero) m := by
  ipra_seq hi [constantBody,subst_constantRow,subst_cell]

theorem constantColumn_exact (A b m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] column (evaluated (constantColumn A b m) b m z) zero (matrix A b one) b := by
  unfold column
  ipra_enter [hi] with [hm] using [subst_cell,subst_evaluated,subst_constantColumn,subst_matrix]
  ipra_scope i _ _ shifting [A,b,m,z]
  refine (evaluated_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ (matrix_lookup _ _ _ _ _ hi (le_refl one)).eqSymm)
  ipra_rw [constantColumn_at A' b' m' i hi] using [subst_value]
  exact constant_value _ _ _ hm

theorem constantColumn_close (A b m z D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] close (evaluated (constantColumn A b m) b m z) (matrix A b one) b zero zero one D :=
  exact_close hd (constantColumn_exact A b m z hm)

#print axioms subst_constantColumn
#print axioms constantColumn_length
#print axioms constantColumn_at
#print axioms constantColumn_exact
#print axioms constantColumn_close

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
