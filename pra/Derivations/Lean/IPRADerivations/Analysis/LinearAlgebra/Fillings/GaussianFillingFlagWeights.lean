import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagSupport
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMultinomialWeights

/-! # Complementary weights on the flag coefficient table

The two diagonal weights multiply to the degree factorial on every
nonzero row of the transposed table, for any choice of padding. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianMultinomialWeights (kernel subst_kernel fock subst_fock paired_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Products (fact)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalDiagramRadix (diagramDegree subst_diagramDegree)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem buffer_integer (g : PTm 2) (D E d M y H : PTm n) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] integerRect (flagBuffer L d H) (retainedFillingCount D d) (succ H) := by
  dsimp only
  ipra_rw [← labelled_count g D E d M y] using [subst_integerRect]
  exact coefficient_table_integer _ _ _ _ _

theorem flag_weights (H : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let t := diagramDegree L d
    let r := retainedFillingCount D d
    let m := succ H
    let N := coordinateCount E M
    let X := adjoint (flagBuffer L d H) r m
    let K := kernel (succ t) N t m
    let F := fock (succ t) N t m
    Γ ⊢[PRAAx] same (rightMap K (rightMap F X m m r) m m r)
      (matScale (naturalPoint (fact t)) X m r) m r := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,c,h] using [subst_fillingValid,subst_covers,subst_assignedDimensions,
    subst_cell,subst_rightMap,subst_kernel,subst_fock,subst_adjoint,subst_flagBuffer,subst_matScale,
    subst_naturalPoint,subst_diagramDegree,subst_labelled,subst_retainedFillingCount,
    subst_coordinateCount,fact]
  refine paired_at _ _ _ (buffer_integer g _ _ _ _ _ _) hi hj (.impI ?_)
  exact labelled_support hd.wk c.wk h.wk hj.wk hi.wk Prf.hyp0

#print axioms buffer_integer
#print axioms flag_weights

end LeanProofs.IPRA.Analysis.GaussianFillingAction
