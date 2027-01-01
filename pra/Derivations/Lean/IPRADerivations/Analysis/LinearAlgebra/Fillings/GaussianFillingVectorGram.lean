import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSamples

/-! # Gram formula for a column of filling values

The cross inner product of two flag vectors is the product of the
selected minors of the slotwise cross Gram matrices. The selectors
may be any valid columns of the diagram. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap)
open SpreadOrthogonalProjector (adjoint gram)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d : PTm n}

theorem vector_cross_gram_at (W V : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (rightMap (adjoint (vector D W d) m one) (vector D V d) one m one) zero zero ≐
      value D (composition D (adjoints D W d) V d) (columns D d) (columns D d) d := by
  let Y := sequence (var 1) one (columns D d)
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have col : Γ ⊢[PRAAx] entry Y zero ≐ columns D d := sequence_decode (var 1) hz
  have valid : Γ ⊢[PRAAx] diagramRowValid D (entry Y zero) d := by
    ipra_rw [col] using [subst_diagramRowValid]
    exact columns_valid D d hd
  refine ipra_chain [← matrix_cross_gram_at D W V d Y Y hd hz hz valid valid,
    matrix_at _ _ _ _ _ hz hz, ?_]
  ipra_rw [col] using [subst_value]

theorem vector_gram_at (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (gram (vector D W d) m one) zero zero ≐
      value D (grams D W d) (columns D d) (columns D d) d :=
  vector_cross_gram_at W W hd

#print axioms vector_cross_gram_at
#print axioms vector_gram_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
