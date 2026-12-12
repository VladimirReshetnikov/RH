import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueDeterminant

/-! Pass the determinant congruence to all columns of the multiplication
operator. No coefficient condition outside the square is used. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable)
open TerminalCrossScalar (rows scalar reduced)
open TerminalIndexSplit (agrees subst_agrees)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same sameRow)
open private compare_source_cells from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem actions (F m X Y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] scalarRows X m ≐ scalarRows Y m) :
    Γ ⊢[PRAAx] same (action F X m) (action F Y m) m := by
  have a : Γ ⊢[PRAAx] agrees (scalarRows X m) (scalarRows Y m) m := by
    ipra_rw [e] using [subst_agrees]
    unfold agrees
    ipra_enter [_hi]
    exact .eqRefl _
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,a] using [subst_action,subst_agrees,subst_scalarRows]
  ipra_scope [i,j] sh Δ shifting [F,m,X,Y]
  exact compare_source_cells _ _ _ m' zero zero (embed scalarZero) i j hm
    (embedded_row_shape F' m' zero) (embedded_row_shape X' m' zero) (embedded_row_shape Y' m' zero)
    a hi hj

theorem determinant_actions (F m A B d k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matrix (rows F m) m (embeddedTable A k d) (embeddedTable B k d) d k k) :
    Γ ⊢[PRAAx] same (action (rows F m) (scalar F m A k d) m)
      (action (rows F m) (scalar F m B k d) m) m :=
  actions _ _ _ _ hm ((reduced F m A k d hm).eqTrans
    ((raw_determinants _ _ A B d k hm e).eqTrans (reduced F m B k d hm).eqSymm))

#print axioms actions
#print axioms determinant_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
