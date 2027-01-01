import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowInsertion
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegralIntertwiner

/-! # Common-row insertion costs no additional denominator

For a vector obtained from the smaller diagram by insertion,
the denominator clearing the smaller projection suffices. The
insertion matrix is integral because it uses only identity minors. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianIntegerCells (integerRect integral_intertwiner)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E F M y : PTm n} {g : PTm 2}

namespace GaussianFillingAction

theorem inclusion_integer {a x Y U : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (e : Γ ⊢[PRAAx] extensions g x A a D d Y) (hu : Γ ⊢[PRAAx] integerInputs D U d) :
    Γ ⊢[PRAAx] integerRect (inclusion A a D d Y U) (retainedFillingCount D d)
      (retainedFillingCount A a) := by
  refine matrix_integer hu (increasing_marked hd) ?_
  unfold markedRowsValid
  ipra_enter [hi] with [e] using [subst_extensions,subst_retainedFillingCount,
    subst_diagramRowValid,subst_entry]
  exact (extension_at e hi).andE₁

#print axioms inclusion_integer

end GaussianFillingAction

namespace GaussianFillingBranch

open GaussianFillingAction (columns initialFilling labelled flagProjection assignedDimensions
  inclusion_integer identityInputs_integer)

theorem embedding_integer (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d) :
    Γ ⊢[PRAAx] integerRect (embedding A D d) (retainedFillingCount D d) (retainedFillingCount A d) :=
  inclusion_integer hd (embedded_extensions ha b) (identityInputs_integer _ _)

theorem row_denominator {X Y t s : PTm n} (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (lift : let m := retainedFillingCount D d
            let k := retainedFillingCount A d
            Γ ⊢[PRAAx] same X (rightMap (embedding A D d) Y m k t) m t)
    (small : let k := retainedFillingCount A d
             let Q := flagProjection (labelled g A E d M y) d
             Γ ⊢[PRAAx] integerRect (matScale s (rightMap Q Y k k t) k t) k t) :
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g D F d M y) d
    Γ ⊢[PRAAx] integerRect (matScale s (rightMap P X m m t) m t) m t :=
  integral_intertwiner (row_insertion ha hd b r drop ia id c h u) (embedding_integer ha hd b) lift small

#print axioms embedding_integer
#print axioms row_denominator

end GaussianFillingBranch

end LeanProofs.IPRA.Analysis
