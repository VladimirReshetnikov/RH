import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchColumn
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchIncreasing

/-! # Branching through a unit column

The pivot products and the action of the eliminated matrices separate
the dependence on the input from the unit seed of the smaller diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (seedAt_gram operator subst_operator vector subst_vector columns subst_columns
  initialFilling subst_initialFilling)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matId matScale subst_matScale matScale_at)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (gram adjoint subst_adjoint)
open TerminalFillingDiagramRows (increasingFilling)
open TerminalFillingProductAction (subst_height fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)
open TerminalRowIncreasing (subst_increasingRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d : PTm n}

theorem newColumns_increasing (A D d : PTm n) :
    Γ ⊢[PRAAx] increasingFilling A (newColumns A D d) d := by
  unfold increasingFilling
  ipra_enter [hk] using [subst_newColumns,subst_entry,subst_increasingRows,subst_height]
  ipra_rw [newColumns_at _ _ hk] using [subst_increasingRows]
  exact selected_increasing _ _

theorem branchSeed_gram (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d) :
    Γ ⊢[PRAAx] gram (branchSeed A D d) (retainedFillingCount A d) one ≐ matId one :=
  seedAt_gram ha (newColumns_valid b r) (newColumns_increasing _ _ _)

theorem branch_column (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let V := rightMap (adjoint (embedding A D d) m k) (vector D W d) k m one
    let U := operator A (transformed A W d) d
    Γ ⊢[PRAAx] same (matScale (clearingProduct A D W d) V k one)
      (matScale (multiplierProduct A D W d) (rightMap U (branchSeed A D d) k k one) k one) k one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [ha,hd,b,r,init] using [subst_fillingValid,subst_branches,subst_room,
    subst_columns,subst_initialFilling,subst_matScale,subst_clearingProduct,subst_multiplierProduct,
    subst_rightMap,subst_adjoint,subst_embedding,subst_vector,subst_retainedFillingCount,subst_operator,
    subst_transformed,subst_branchSeed]
  ipra_scope [i,j] sh Δ shifting [W]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [matScale_at _ _ _ _ _ _ hi (le_refl one),branch_column_at W' ha hd b r init hi,
    ← matScale_at _ _ _ _ _ _ hi (le_refl one)]

#print axioms newColumns_increasing
#print axioms branchSeed_gram
#print axioms branch_column

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
