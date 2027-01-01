import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchBlockMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCompression
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchWeight

/-! # Compression of the filling action for block diagonal matrices

Both selectors in the compressed entry are extended. A slot with
an extra box therefore contributes exactly one last diagonal entry. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.IntervalBranch (below)
open GaussianFillingAction (factor factor_at value operator subst_operator operator_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianScalarDeterminant (subst_scalarDet)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)
open TerminalFillingMinorAction (subst_minorTable)
open TerminalFillingProductAction (height fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)
open TerminalNullFrame.MonomialValue (paired_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D F W S P Q k d : PTm n}

theorem block_factor (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d)
    (hp : Γ ⊢[PRAAx] diagramRowValid A P d) (hq : Γ ⊢[PRAAx] diagramRowValid A Q d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] factor D F (extend A D P d) (extend A D Q d) k ≐
      qmul (below (height (entry A k)) (height (entry D k)) (entry S k) qone) (factor A W P Q k) := by
  dsimp only [factor]
  have c := branch_at b hk
  ipra_rw [extend_at A D P hk,extend_at A D Q hk,(room_at r hk).andE₁] using
    [subst_minorTable,subst_scalarDet]
  exact block_minor (finalBlocks_at h hk) (diagram_row_at _ _ _ _ hp hk)
    (diagram_row_at _ _ _ _ hq hk) c.andE₁ c.andE₂.andE₁

theorem block_value (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d)
    (hp : Γ ⊢[PRAAx] diagramRowValid A P d) (hq : Γ ⊢[PRAAx] diagramRowValid A Q d) :
    Γ ⊢[PRAAx] value D F (extend A D P d) (extend A D Q d) d ≐
      qmul (blockWeight A D S d) (value A W P Q d) := by
  unfold value blockWeight
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [b,r,h,hp,hq] using [subst_extend,subst_branches,subst_room,
    subst_finalBlocks,subst_diagramRowValid]
  exact ipra_chain [factor_at _ _ _ _ _,block_factor b r h hp hq hk,
    ← qmul_congr (weight_at _ _ _ _) (factor_at _ _ _ _ _)]

theorem block_compression (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let J := embedding A D d
    Γ ⊢[PRAAx] same (rightMap (adjoint J m k) (rightMap (operator D F d) J m m k) k m k)
      (matScale (blockWeight A D S d) (operator A W d) k k) k k := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [ha,hd,b,r,h] using [subst_fillingValid,subst_branches,subst_room,
    subst_finalBlocks,subst_retainedFillingCount,subst_embedding,subst_cell,subst_rightMap,
    subst_adjoint,subst_operator,subst_matScale,subst_blockWeight]
  ipra_scope [i,j] sh Δ shifting [F,A,W,d]
  exact ipra_chain [compression_at F' ha hd b hi hj,block_value b r h
    (decoded_valid _ _ i ha) (decoded_valid _ _ j ha),← qmul_congr (.eqRefl _)
      (operator_at A' W' d' hi hj),← matScale_at _ _ _ _ _ _ hi hj]

#print axioms block_factor
#print axioms block_value
#print axioms block_compression

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
